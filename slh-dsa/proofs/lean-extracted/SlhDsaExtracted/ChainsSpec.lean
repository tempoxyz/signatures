import SlhDsaExtracted.Funs
import SlhDsaExtracted.ShakeSpec
import SlhDsaExtracted.HashSuiteSpec
import SlhDsaExtracted.UtilSpec
import HashSig.SLHDSA.Wots
import HashSig.SLHDSA.Concrete.FIPS

/-!
# SLH-DSA-SHAKE-128s Batch Hash & WOTS+ Chain Refinement

Proves panic-freedom and exact VCVio refinement for the extracted SHAKE-128s
batch hashers and single-lane (`keccak_backend = "soft"`, `par = 1`) WOTS+
chain scheduler:
- `f_many_refines_vcvio`: FORS leaf hashing over `Shake.f`
- `h_many_refines_vcvio`: FORS internal node hashing over `Shake.h`
- `f_chains_refines_vcvio`: WOTS+ chain computation against `SLHDSA.chain`
-/

set_option maxHeartbeats 1600000

namespace SlhDsaExtracted.ChainsSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.HashSuiteSpec
open SlhDsaExtracted.UtilSpec
open SLHDSA SLHDSA.Concrete

/-! ## Local helpers -/

private theorem bind_ok_pair {α β γ : Type _} (x : α) (y : β) (f : α → β → Result γ) :
    (do let (a, b) ← (ok (x, y) : Result (α × β)); f a b) = f x y := by
  rw [bind_ok]; rfl

private theorem bind_ok_triple {α β γ δ : Type _} (x : α) (y : β) (z : γ)
    (f : α → β → γ → Result δ) :
    (do let (a, b, c) ← (ok (x, y, z) : Result (α × β × γ)); f a b c) = f x y z := by
  rw [bind_ok]; rfl

private theorem bind_ok_5 {α β γ δ ε ζ : Type _} (a : α) (b : β) (c : γ) (d : δ) (e : ε)
    (f : α → β → γ → δ → ε → Result ζ) :
    (do let (x1, x2, x3, x4, x5) ← (ok (a, b, c, d, e) : Result (α × β × γ × δ × ε)); f x1 x2 x3 x4 x5) =
      f a b c d e := by
  rw [bind_ok]; rfl

private theorem loop_step_cont {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a a' : α} {r : Result β}
    (hstep : body a = ok (cont a')) (hrest : loop body a' = r) :
    loop body a = r := by
  rw [loop.eq_1, hstep, bind_ok]; dsimp only; exact hrest

private theorem loop_step_done {α β : Type _} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β}
    (hstep : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, hstep, bind_ok]

private theorem of_wp {α : Type _} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

private theorem range_next_some {s e : Usize} (h : s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (some s, { start := ⟨BitVec.ofNat _ (s.val + 1)⟩, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : s < e := h
  simp only [hlt, ↓reduceIte]
  have hadd : (s + 1#usize : Result Usize) = ok ⟨BitVec.ofNat _ (s.val + 1)⟩ := by
    have he : e.val < 2 ^ System.Platform.numBits := e.hBounds
    obtain ⟨u, hu, huv⟩ := of_wp (e := s + 1#usize) (P := fun u => u.val = s.val + 1) (by step; omega)
    rw [hu]; congr 1; apply UScalar.eq_of_val_eq
    rw [huv]
    change _ = (s.val + 1) % 2 ^ System.Platform.numBits
    rw [Nat.mod_eq_of_lt (by omega)]
  rw [hadd, bind_ok]

private theorem range_next_none {s e : Usize} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_usize { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : ¬ s < e := h
  simp only [hlt, ↓reduceIte]

private theorem usize_mk_val (n : Nat) (hn : n ≤ Usize.max) :
    (⟨BitVec.ofNat _ n⟩ : Usize).val = n := by
  change n % 2 ^ System.Platform.numBits = n
  have hlt : n < 2 ^ System.Platform.numBits := by
    have hmax : Usize.max = 2 ^ System.Platform.numBits - 1 := by
      simp [Usize.max, Usize.numBits]
    have hpos : 0 < 2 ^ System.Platform.numBits := Nat.two_pow_pos _
    omega
  rw [Nat.mod_eq_of_lt hlt]

private theorem u32_mk_val (n : Nat) (hn : n < 2 ^ 32) :
    (⟨BitVec.ofNat 32 n⟩ : U32).val = n := by
  change n % 2 ^ 32 = n
  exact Nat.mod_eq_of_lt hn

private theorem fors_tree_clone_eq (a : slh_dsa.address.ForsTree) :
    slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.ForsTree.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
  simp [bind_ok]

private theorem wots_hash_clone_eq (a : slh_dsa.address.WotsHash) :
    slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone a = ok a := by
  unfold slh_dsa.address.WotsHash.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone
    zerocopy.byteorder.U64.Insts.CoreCloneClone.clone
  simp [bind_ok]

private theorem fors_index_spec (i : Usize) (hi : i.val < 2 ^ 32) :
    slh_dsa.fors.index i = ok ⟨BitVec.ofNat 32 i.val⟩ := by
  unfold slh_dsa.fors.index Usize.Insts.CoreConvertTryIntoU32.try_into
    Aeneas.Std.Mono.result_expect
  have hle : i.val ≤ UScalar.max .U32 := by scalar_tac
  simp only [hle, ↓reduceIte, bind_ok]

private theorem wots_chain_spec (i : Usize) (hi : i.val < 2 ^ 32) :
    slh_dsa.wots.chain i = ok ⟨BitVec.ofNat 32 i.val⟩ := by
  unfold slh_dsa.wots.chain Usize.Insts.CoreConvertTryIntoU32.try_into
    Aeneas.Std.Mono.result_expect
  have hle : i.val ≤ UScalar.max .U32 := by scalar_tac
  simp only [hle, ↓reduceIte, bind_ok]

private theorem fors_closure_spec (c : Array U16 14#usize) (i : Usize) (hi : i.val < 14) :
    ∃ r : U32,
      slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call c i = ok r ∧
      r.val = i.val * 4096 + (c.val[i.val]'(by rw [c.property]; exact hi)).val := by
  unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.closure.Insts.CoreOpsFunctionFnTupleUsize.call
    typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.U32
    Aeneas.Std.Mono.ha_index_usize lift core.convert.num.FromU32U16.from
  rw [fors_index_spec i (by omega), bind_ok]
  set i0 : U32 := ⟨BitVec.ofNat 32 i.val⟩
  have hi0 : i0.val = i.val := u32_mk_val i.val (by omega)
  have hshl : ∃ i1 : U32, (i0 <<< 12#u32 : Result U32) = ok i1 ∧ i1.val = i.val * 4096 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := i0 <<< 12#u32) (P := fun u => u.val = (i0.val * 4096) % 2 ^ 32)
      (by step as ⟨u, hu, _⟩; rw [hu, Nat.shiftLeft_eq]; simp [U32.size, U32.numBits])
    refine ⟨u, hu, ?_⟩
    rw [huv, hi0, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i1, hi1, hi1_val⟩ := hshl
  rw [hi1, bind_ok]
  have hidx : Array.index_usize c i = ok (c.val[i.val]'(by rw [c.property]; exact hi)) := by
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize c i)
      (P := fun v => v = c.val[i.val]'(by rw [c.property]; exact hi))
      (by step; assumption)
    rw [hv, hvv]
  rw [hidx, bind_ok, bind_ok]
  set ci := c.val[i.val]'(by rw [c.property]; exact hi)
  have hci_le : ci.val < 65536 := by scalar_tac
  have hcast_val : (UScalar.cast .U32 ci).val = ci.val := by scalar_tac
  obtain ⟨r, hr, hrv⟩ := of_wp (e := i1 + UScalar.cast .U32 ci)
    (P := fun r => r.val = i1.val + (UScalar.cast .U32 ci).val)
    (by step; omega)
  exact ⟨r, hr, by rw [hrv, hi1_val, hcast_val]⟩

/-! ## Part 1: `f_many` and `h_many` refinement -/

/-- Exact refinement and panic-freedom for `Shake::f_many` (FORS leaf hashing). -/
theorem f_many_refines_vcvio
    (pk_seed : Array U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = vAdrs.type)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hht : adrs.tree_height.val.val = vAdrs.word2)
    (c : Array U16 14#usize) (vals : Slice (Array U8 16#usize))
    (hlen : vals.val.length ≤ 14) :
    ∃ (out : Slice (Array U8 16#usize)) (hout_len : out.val.length = vals.val.length),
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many ht adrs c vals = ok out ∧
      ∀ (i : Nat) (hi : i < vals.val.length),
        arrayToBytes (out.val[i]'(by omega)) =
          shakeF (arrayToBytes pk_seed)
            (vAdrs.setTreeIndex (i * 4096 + (c.val[i]'(by rw [c.property]; simp; omega)).val))
            (arrayToBytes (vals.val[i]'hi)) := by
  unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many
    Aeneas.Std.Mono.range_into_iter
  rw [fors_tree_clone_eq, bind_ok, bind_ok]
  have hloop : ∀ (k : Nat) (s : Usize) (cur : Slice (Array U8 16#usize))
      (a : slh_dsa.address.ForsTree),
      s.val + k = vals.val.length →
      (hcl : cur.val.length = vals.val.length) →
      a.layer_adrs.val.val = vAdrs.layer →
      a.tree_adrs_high.val = 0#u32 →
      a.tree_adrs_low.val.val = vAdrs.tree →
      a.type_const.val.val = vAdrs.type →
      a.key_pair_adrs.val.val = vAdrs.word1 →
      a.tree_height.val.val = vAdrs.word2 →
      (∀ (j : Nat) (hj : j < vals.val.length),
        if j < s.val then
          arrayToBytes (cur.val[j]'(by omega)) =
            shakeF (arrayToBytes pk_seed)
              (vAdrs.setTreeIndex (j * 4096 + (c.val[j]'(by rw [c.property]; simp; omega)).val))
              (arrayToBytes (vals.val[j]'hj))
        else cur.val[j]'(by omega) = vals.val[j]'hj) →
      ∃ (out : Slice (Array U8 16#usize)) (hout_len : out.val.length = vals.val.length),
        slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many_loop c
          { start := s, «end» := Slice.len vals } ht cur a = ok out ∧
        ∀ (j : Nat) (hj : j < vals.val.length),
          arrayToBytes (out.val[j]'(by omega)) =
            shakeF (arrayToBytes pk_seed)
              (vAdrs.setTreeIndex (j * 4096 + (c.val[j]'(by rw [c.property]; simp; omega)).val))
              (arrayToBytes (vals.val[j]'hj)) := by
    intro k
    induction k with
    | zero =>
      intro s cur a hsk hcl _ _ _ _ _ _ hinv_cur
      refine ⟨cur, hcl, ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many_loop
        apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many_loop.body
        rw [range_next_none (by simp [Slice.len]; omega), bind_ok_pair]
      · intro j hj
        have hlt : j < s.val := by omega
        simpa [hlt] using hinv_cur j hj
    | succ k ih =>
      intro s cur a hsk hcl hl hth htl hty hkp' hht' hinv_cur
      have hs_lt : s.val < vals.val.length := by omega
      have hs_lt_cur : s.val < cur.val.length := by omega
      have hs1_le : s.val + 1 ≤ Usize.max := by scalar_tac
      obtain ⟨r, hr, hr_val⟩ := fors_closure_spec c s (by omega)
      set a1 : slh_dsa.address.ForsTree := { a with tree_index := { val := r } }
      have hadrs1 : ∀ sl, zerocopy.IntoBytes.as_bytes_1.default a1 = ok sl →
          listU8ToByteArray sl.val = shakeAddress (vAdrs.setTreeIndex (s.val * 4096 + (c.val[s.val]'(by rw [c.property]; simp; omega)).val)) := by
        apply adrs_fors_tree_refines_vcvio a1 _
        · simpa [a1, Adrs.setTreeIndex] using hl
        · simpa [a1] using hth
        · simpa [a1, Adrs.setTreeIndex] using htl
        · simpa [a1, Adrs.setTreeIndex] using hty
        · simpa [a1, Adrs.setTreeIndex] using hkp'
        · simpa [a1, Adrs.setTreeIndex] using hht'
        · simpa [a1, Adrs.setTreeIndex] using hr_val
      have hcur_s : cur.val[s.val]'hs_lt_cur = vals.val[s.val]'hs_lt := by
        have h := hinv_cur s.val hs_lt
        simpa [Nat.lt_irrefl] using h
      obtain ⟨a3, ha3, ha3_eq⟩ := f_refines_vcvio pk_seed ht hinv a1 (cur.val[s.val]'hs_lt_cur) _ hadrs1
      obtain ⟨out, hout_len, hout, hout_eq⟩ :=
        ih ⟨BitVec.ofNat _ (s.val + 1)⟩ (cur.set s a3) a1
          (by rw [usize_mk_val _ hs1_le]; omega)
          (by simp [hcl])
          hl hth htl hty hkp' hht'
          (by
            intro j hj
            rw [usize_mk_val _ hs1_le]
            by_cases hjs : j = s.val
            · have hlt' : j < s.val + 1 := by omega
              simp only [hlt', ↓reduceIte]
              have hget : (cur.set s a3).val[j]'(by simp [hcl]; exact hj) = a3 := by
                subst hjs; simp [Slice.set, Slice.setAtNat, List.getElem_set_self]
              rw [hget, ha3_eq, hcur_s]; subst hjs; rfl
            · have hget : (cur.set s a3).val[j]'(by simp [hcl]; exact hj) = cur.val[j]'(by omega) := by
                simp [Slice.set, Slice.setAtNat, List.getElem_set_ne (Ne.symm hjs)]
              rw [hget]
              by_cases hjlt : j < s.val
              · have hlt' : j < s.val + 1 := by omega
                simp only [hlt', ↓reduceIte]
                simpa [hjlt] using hinv_cur j hj
              · have hlt' : ¬ j < s.val + 1 := by omega
                simp only [hlt', ↓reduceIte]
                simpa [hjlt] using hinv_cur j hj)
      refine ⟨out, hout_len, ?_, hout_eq⟩
      unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many_loop
      apply loop_step_cont (a' := ({ start := ⟨BitVec.ofNat _ (s.val + 1)⟩, «end» := Slice.len vals }, cur.set s a3, a1))
      · dsimp only
        unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_many_loop.body
        rw [range_next_some (by simp [Slice.len]; omega), bind_ok_pair]; dsimp only
        have hcl1 : slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_1.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call c (a, s) = ok a1 := by
          unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_1.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call
            zerocopy.byteorder.U32BigEndian.set
          simp [hr, a1]
        have hidx : Slice.index_usize cur s = ok (cur.val[s.val]'hs_lt_cur) := by
          obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize cur s)
            (P := fun v => v = cur.val[s.val]'hs_lt_cur) (by step; assumption)
          rw [hv, hvv]
        have hmut : Slice.index_mut_usize cur s = ok (cur.val[s.val]'hs_lt_cur, fun x => cur.set s x) := by
          unfold Slice.index_mut_usize
          rw [hidx]; simp
        rw [hcl1, bind_ok, hidx, bind_ok, ha3, bind_ok, hmut, bind_ok_pair]
      · exact hout
  exact hloop vals.val.length 0#usize vals adrs (by simp) rfl hlayer htree_hi htree_lo htype hkp hht
    (by intro j hj; simp)

/-- Exact refinement and panic-freedom for `Shake::h_many` (FORS tree hashing). -/
theorem h_many_refines_vcvio
    (pk_seed : Array U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.ForsTree) (vAdrs : Adrs)
    (hlayer : adrs.layer_adrs.val.val = vAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (htype : adrs.type_const.val.val = vAdrs.type)
    (hkp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hht : adrs.tree_height.val.val = vAdrs.word2)
    (c : Array U16 14#usize) (ht_u32 : U32) (hht_lt : ht_u32.val < 12)
    (pairs out0 : Slice (Array U8 16#usize))
    (hout_len : out0.val.length ≤ 14)
    (hpairs_len : 2 * out0.val.length ≤ pairs.val.length) :
    ∃ (out : Slice (Array U8 16#usize)) (hout_len' : out.val.length = out0.val.length),
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many ht adrs (c, ht_u32) pairs out0 = ok out ∧
      ∀ (i : Nat) (hi : i < out0.val.length),
        arrayToBytes (out.val[i]'(by omega)) =
          shakeH (arrayToBytes pk_seed)
            (vAdrs.setTreeIndex ((i * 4096 + (c.val[i]'(by rw [c.property]; simp; omega)).val) / 2 ^ (ht_u32.val + 1)))
            (arrayToBytes (pairs.val[2 * i]'(by omega)))
            (arrayToBytes (pairs.val[2 * i + 1]'(by omega))) := by
  unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many
    Aeneas.Std.Mono.range_into_iter
  simp only [fors_tree_clone_eq, bind_ok]
  have hloop : ∀ (k : Nat) (s : Usize) (cur : Slice (Array U8 16#usize))
      (a : slh_dsa.address.ForsTree),
      (hsk : s.val + k = out0.val.length) →
      (hcl : cur.val.length = out0.val.length) →
      a.layer_adrs.val.val = vAdrs.layer →
      a.tree_adrs_high.val = 0#u32 →
      a.tree_adrs_low.val.val = vAdrs.tree →
      a.type_const.val.val = vAdrs.type →
      a.key_pair_adrs.val.val = vAdrs.word1 →
      a.tree_height.val.val = vAdrs.word2 →
      (∀ (j : Nat) (hj : j < s.val),
        arrayToBytes (cur.val[j]'(by omega)) =
          shakeH (arrayToBytes pk_seed)
            (vAdrs.setTreeIndex ((j * 4096 + (c.val[j]'(by rw [c.property]; simp; omega)).val) / 2 ^ (ht_u32.val + 1)))
            (arrayToBytes (pairs.val[2 * j]'(by omega)))
            (arrayToBytes (pairs.val[2 * j + 1]'(by omega)))) →
      ∃ (out : Slice (Array U8 16#usize)) (hout_len' : out.val.length = out0.val.length),
        slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many_loop c
          { start := s, «end» := Slice.len out0 } ht ht_u32 pairs cur a = ok out ∧
        ∀ (j : Nat) (hj : j < out0.val.length),
          arrayToBytes (out.val[j]'(by omega)) =
            shakeH (arrayToBytes pk_seed)
              (vAdrs.setTreeIndex ((j * 4096 + (c.val[j]'(by rw [c.property]; simp; omega)).val) / 2 ^ (ht_u32.val + 1)))
              (arrayToBytes (pairs.val[2 * j]'(by omega)))
              (arrayToBytes (pairs.val[2 * j + 1]'(by omega))) := by
    intro k
    induction k with
    | zero =>
      intro s cur a hsk hcl _ _ _ _ _ _ hinv_cur
      refine ⟨cur, hcl, ?_, fun j hj => hinv_cur j (by omega)⟩
      unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many_loop
      apply loop_step_done; dsimp only
      unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many_loop.body
      rw [range_next_none (by simp [Slice.len]; omega), bind_ok_pair]
    | succ k ih =>
      intro s cur a hsk hcl hl hth htl hty hkp' hht' hinv_cur
      have hs_lt : s.val < out0.val.length := by omega
      have hs1_le : s.val + 1 ≤ Usize.max := by scalar_tac
      obtain ⟨r, hr, hr_val⟩ := fors_closure_spec c s (by omega)
      obtain ⟨sh, hsh, hsh_val⟩ := of_wp (e := ht_u32 + 1#u32) (P := fun u => u.val = ht_u32.val + 1) (by step; omega)
      obtain ⟨r2, hr2, hr2_val⟩ := of_wp (e := r >>> sh) (P := fun u => u.val = r.val / 2 ^ sh.val)
        (by step as ⟨u, hu, _⟩; rw [hu, Nat.shiftRight_eq_div_pow])
      set a1 : slh_dsa.address.ForsTree := { a with tree_index := { val := r2 } }
      have hadrs1 : ∀ sl, zerocopy.IntoBytes.as_bytes_1.default a1 = ok sl →
          listU8ToByteArray sl.val = shakeAddress (vAdrs.setTreeIndex
            ((s.val * 4096 + (c.val[s.val]'(by rw [c.property]; simp; omega)).val) / 2 ^ (ht_u32.val + 1))) := by
        apply adrs_fors_tree_refines_vcvio a1 _
        · simpa [a1, Adrs.setTreeIndex] using hl
        · simpa [a1] using hth
        · simpa [a1, Adrs.setTreeIndex] using htl
        · simpa [a1, Adrs.setTreeIndex] using hty
        · simpa [a1, Adrs.setTreeIndex] using hkp'
        · simpa [a1, Adrs.setTreeIndex] using hht'
        · simpa [a1, Adrs.setTreeIndex, hr_val, hsh_val] using hr2_val
      obtain ⟨i2, hi2, hi2_val⟩ := of_wp (e := 2#usize * s) (P := fun u => u.val = 2 * s.val)
        (by step; scalar_tac)
      obtain ⟨i3, hi3, hi3_val⟩ := of_wp (e := i2 + 1#usize) (P := fun u => u.val = 2 * s.val + 1)
        (by step; scalar_tac)
      have hp0 : Slice.index_usize pairs i2 = ok (pairs.val[2 * s.val]'(by omega)) := by
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize pairs i2)
          (P := fun v => v = pairs.val[i2.val]'(by omega)) (by step; assumption)
        rw [hv, hvv]; simp [hi2_val]
      have hp1 : Slice.index_usize pairs i3 = ok (pairs.val[2 * s.val + 1]'(by omega)) := by
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize pairs i3)
          (P := fun v => v = pairs.val[i3.val]'(by omega)) (by step; assumption)
        rw [hv, hvv]; simp [hi3_val]
      obtain ⟨a4, ha4, ha4_eq⟩ := h_refines_vcvio pk_seed ht hinv a1
        (pairs.val[2 * s.val]'(by omega)) (pairs.val[2 * s.val + 1]'(by omega)) _ hadrs1
      obtain ⟨out, hout_len', hout, hout_eq⟩ :=
        ih ⟨BitVec.ofNat _ (s.val + 1)⟩ (cur.set s a4) a1
          (by rw [usize_mk_val _ hs1_le]; omega)
          (by simp [hcl])
          hl hth htl hty hkp' hht'
          (by
            intro j hj
            rw [usize_mk_val _ hs1_le] at hj
            by_cases hjs : j = s.val
            · have hget : (cur.set s a4).val[j]'(by simp [hcl]; omega) = a4 := by
                subst hjs; simp [Slice.set, Slice.setAtNat, List.getElem_set_self]
              rw [hget, ha4_eq]; subst hjs; rfl
            · have hget : (cur.set s a4).val[j]'(by simp [hcl]; omega) = cur.val[j]'(by omega) := by
                simp [Slice.set, Slice.setAtNat, List.getElem_set_ne (Ne.symm hjs)]
              rw [hget]
              exact hinv_cur j (by omega))
      refine ⟨out, hout_len', ?_, hout_eq⟩
      unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many_loop
      apply loop_step_cont (a' := ({ start := ⟨BitVec.ofNat _ (s.val + 1)⟩, «end» := Slice.len out0 }, cur.set s a4, a1))
      · dsimp only
        unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.h_many_loop.body
        rw [range_next_some (by simp [Slice.len]; omega), bind_ok_pair]; dsimp only
        have hcl2 : slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_2.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call (c, ht_u32) (a, s) = ok a1 := by
          unfold slh_dsa.fors.ForsParams.fors_pk_from_sig.closure_2.Insts.CoreOpsFunctionFnPairMutForsTreeUsize.call
            zerocopy.byteorder.U32BigEndian.set
          simp [hr, hsh, hr2, a1]
        have hmut : Slice.index_mut_usize cur s = ok (cur.val[s.val]'(by omega), fun x => cur.set s x) := by
          unfold Slice.index_mut_usize
          have hidx : Slice.index_usize cur s = ok (cur.val[s.val]'(by omega)) := by
            obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize cur s)
              (P := fun v => v = cur.val[s.val]'(by omega)) (by step; assumption)
            rw [hv, hvv]
          rw [hidx]; simp
        rw [hcl2, bind_ok, hi2, bind_ok, hp0, bind_ok, hi3, bind_ok, hp1, bind_ok, ha4, bind_ok, hmut, bind_ok_pair]
      · exact hout
  exact hloop out0.val.length 0#usize out0 adrs (by simp) rfl hlayer htree_hi htree_lo htype hkp hht
    (by intro j hj; simp at hj)

/-! ## Part 2: `load`, `store`, `template`, `splat`, `run_first_block`, `find_next_chain`, and `f_chains` -/

private theorem u64_to_le_bytes_from_le_bytes_list (bs : List U8) (h : bs.length = 8) :
    (core.num.U64.to_le_bytes (u64FromLe8 bs 0 (by omega))).val = bs := by
  let a : Array U8 8#usize := Array.make 8#usize bs h
  have h1 := to_le_bytes_from_le_bytes a
  have heq : core.num.U64.from_le_bytes a = u64FromLe8 bs 0 (by omega) := by
    unfold u64FromLe8
    congr 1
    cases bs with
    | nil => simp at h
    | cons b0 r1 => cases r1 with
      | nil => simp at h
      | cons b1 r2 => cases r2 with
        | nil => simp at h
        | cons b2 r3 => cases r3 with
          | nil => simp at h
          | cons b3 r4 => cases r4 with
            | nil => simp at h
            | cons b4 r5 => cases r5 with
              | nil => simp at h
              | cons b5 r6 => cases r6 with
                | nil => simp at h
                | cons b6 r7 => cases r7 with
                  | nil => simp at h
                  | cons b7 r8 => cases r8 with
                    | nil => rfl
                    | cons _ _ => simp at h
  rw [← heq]; simpa [a, Array.make] using h1

private theorem patch_hash_word_to_le_bytes (w : U64) (h : U32) :
    ∃ w1 : U64,
      (do
        let i4 ← lift (w &&& 4294967295#u64)
        let a2 ← lift (core.num.U32.to_be_bytes h)
        let i5 ← lift (core.num.U32.from_le_bytes a2)
        let i6 ← lift (core.convert.num.FromU64U32.from i5)
        let i7 ← i6 <<< 32#i32
        lift (i4 ||| i7)) = ok w1 ∧
      (core.num.U64.to_le_bytes w1).val =
        (core.num.U64.to_le_bytes w).val.take 4 ++ u32ToBeBytes h := by
  unfold lift core.convert.num.FromU64U32.from
  rw [bind_ok, bind_ok, bind_ok, bind_ok]
  set a2 := core.num.U32.to_be_bytes h
  set i5 := core.num.U32.from_le_bytes a2
  set i6 : U64 := UScalar.cast .U64 i5
  have hshl : ∃ i7 : U64, (i6 <<< 32#i32 : Result U64) = ok i7 ∧ i7.val = i5.val * 2 ^ 32 := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := i6 <<< 32#i32) (P := fun u => u.val = (i6.val * 2 ^ 32) % 2 ^ 64)
      (by step as ⟨u, hu, _⟩; rw [hu, Nat.shiftLeft_eq]; simp [U64.size, U64.numBits])
    refine ⟨u, hu, ?_⟩
    have hi6 : i6.val = i5.val := by scalar_tac
    have hi5_lt : i5.val < 2 ^ 32 := by scalar_tac
    rw [huv, hi6, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨i7, hi7, hi7_val⟩ := hshl
  refine ⟨(w &&& 4294967295#u64) ||| i7, ?_, ?_⟩
  · change (do let i7 ← i6 <<< 32#i32; ok ((w &&& 4294967295#u64) ||| i7)) = _
    rw [hi7]; simp
  have hlo : (w &&& 4294967295#u64).val = w.val % 2 ^ 32 := by
    change (w.bv &&& BitVec.ofNat 64 4294967295).toNat = w.bv.toNat % 2 ^ 32
    have hmask : BitVec.ofNat 64 4294967295 = BitVec.ofNat 64 (2 ^ 32 - 1) := rfl
    rw [hmask, BitVec.toNat_and, BitVec.toNat_ofNat]
    have hmod : (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
    rw [hmod, Nat.and_two_pow_sub_one_eq_mod]
  have hbit : ∀ n : Nat,
      ((w &&& 4294967295#u64) ||| i7).val.testBit n =
        if n < 32 then w.val.testBit n else i5.val.testBit (n - 32) := by
    intro n
    have hor_val : ((w &&& 4294967295#u64) ||| i7).val = (w &&& 4294967295#u64).val ||| i7.val :=
      BitVec.toNat_or (x := (w &&& 4294967295#u64).bv) (y := i7.bv)
    rw [hor_val, hlo, hi7_val, Nat.testBit_or, Nat.testBit_mod_two_pow,
        show i5.val * 2 ^ 32 = i5.val <<< 32 from (Nat.shiftLeft_eq _ _).symm, Nat.testBit_shiftLeft]
    by_cases hn : n < 32
    · simp [hn, show ¬(32 ≤ n) by omega]
    · simp [hn, show 32 ≤ n by omega]
  have hle_testBit : ∀ (x : U64) (k j : Nat) (hk : k < 8) (hj : j < 8),
      ((core.num.U64.to_le_bytes x).val[k]'(by simp [core.num.U64.to_le_bytes, BitVec.toLEBytes_length]; exact hk)).val.testBit j =
        x.val.testBit (8 * k + j) := by
    intro x k j hk hj
    unfold core.num.U64.to_le_bytes
    simp only [Array.from_val, List.getElem_map]
    have hk' : k < x.bv.toLEBytes.length := by simp [BitVec.toLEBytes_length]; exact hk
    have h1 : (⟨x.bv.toLEBytes[k]'hk'⟩ : U8).val.testBit j = (x.bv.toLEBytes[k]!)[j]! := by
      rw [← List.Inhabited_getElem_eq_getElem! _ _ hk']
      exact (BitVec.getElem!_eq_testBit_toNat _ _).symm
    rw [h1, BitVec.getElem!_toLEBytes x.bv k j hj, BitVec.getElem!_eq_testBit_toNat]
    rfl
  have hi5_testBit : ∀ (k j : Nat) (hk : k < 4) (hj : j < 8),
      i5.val.testBit (8 * k + j) = ((u32ToBeBytes h)[k]'(by simp [u32ToBeBytes]; exact hk)).val.testBit j := by
    intro k j hk hj
    have hbe : (List.map U8.bv a2.val) = h.bv.toBEBytes := by
      simp [a2, core.num.U32.to_be_bytes, Array.from_val, List.map_map]
    have h1 : i5.val.testBit (8 * k + j) = (BitVec.fromLEBytes h.bv.toBEBytes)[8 * k + j]! := by
      have hi5_eq : i5.val = (BitVec.fromLEBytes h.bv.toBEBytes).toNat := by
        unfold i5 core.num.U32.from_le_bytes
        change (BitVec.cast (by simp [a2, core.num.U32.to_be_bytes, BitVec.toBEBytes_length])
          (BitVec.fromLEBytes (List.map U8.bv a2.val))).toNat = _
        rw [BitVec.toNat_cast, hbe]
      rw [hi5_eq, BitVec.getElem!_eq_testBit_toNat]
    rw [h1, BitVec.fromLEBytes_getElem!]
    have hdiv : (8 * k + j) / 8 = k := by omega
    have hmod : (8 * k + j) % 8 = j := by omega
    rw [hdiv, hmod]
    have hbe_rev : h.bv.toBEBytes[k]! = h.bv.toLEBytes[3 - k]! := by
      have hlen : h.bv.toLEBytes.length = 4 := by simp [BitVec.toLEBytes_length]
      have hk_be : k < h.bv.toBEBytes.length := by rw [BitVec.toBEBytes_length]; omega
      have hk_le : 3 - k < h.bv.toLEBytes.length := by rw [hlen]; omega
      rw [← List.Inhabited_getElem_eq_getElem! _ _ hk_be, ← List.Inhabited_getElem_eq_getElem! _ _ hk_le]
      simp [BitVec.toBEBytes, List.getElem_reverse, hlen]
    rw [hbe_rev]
    simp only [Byte.testBit]
    rw [← BitVec.getElem!_eq_testBit_toNat, BitVec.getElem!_toLEBytes h.bv (3 - k) j hj, BitVec.getElem!_eq_testBit_toNat]
    have hval_u8 : ∀ (n : Nat), ((⟨BitVec.ofNat 8 n⟩ : U8).val).testBit j = n.testBit j := by
      intro n
      change (BitVec.ofNat 8 n).toNat.testBit j = n.testBit j
      rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow]
      simp [hj]
    have hbv : h.bv.toNat = h.val := rfl
    rw [hbv]
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
    · simp only [u32ToBeBytes, List.getElem_cons_zero, hval_u8]
      change h.val.testBit (8 * 3 + j) = (h.val / 2 ^ 24).testBit j
      rw [Nat.testBit_div_two_pow]; congr 1; omega
    · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero, hval_u8]
      change h.val.testBit (8 * 2 + j) = (h.val / 2 ^ 16 % 2 ^ 8).testBit j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hj]; congr 1; omega
    · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero, hval_u8]
      change h.val.testBit (8 * 1 + j) = (h.val / 2 ^ 8 % 2 ^ 8).testBit j
      rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hj]; congr 1; omega
    · simp only [u32ToBeBytes, List.getElem_cons_succ, List.getElem_cons_zero, hval_u8]
      change h.val.testBit (8 * 0 + j) = (h.val % 2 ^ 8).testBit j
      rw [Nat.testBit_mod_two_pow]; simp [hj]
  apply List.ext_getElem
  · simp [core.num.U64.to_le_bytes, u32ToBeBytes, BitVec.toLEBytes_length]
  · intro k hk1 hk2
    have hk8 : k < 8 := by simpa [core.num.U64.to_le_bytes, BitVec.toLEBytes_length] using hk1
    apply UScalar.eq_of_val_eq
    apply Nat.eq_of_testBit_eq; intro j
    by_cases hj : j < 8
    · rw [hle_testBit _ k j hk8 hj, hbit]
      by_cases hk4 : k < 4
      · rw [List.getElem_append_left (by simp [core.num.U64.to_le_bytes, BitVec.toLEBytes_length]; omega)]
        rw [List.getElem_take, hle_testBit w k j hk8 hj]
        simp [show 8 * k + j < 32 by omega]
      · have hlen4 : ((core.num.U64.to_le_bytes w).val.take 4).length = 4 := by
          simp [core.num.U64.to_le_bytes, BitVec.toLEBytes_length]
        rw [List.getElem_append_right (by omega)]
        simp only [hlen4, show ¬(8 * k + j < 32) by omega, ↓reduceIte]
        rw [show 8 * k + j - 32 = 8 * (k - 4) + j by omega]
        exact hi5_testBit (k - 4) j (by omega) hj
    · have hlt1 : ((core.num.U64.to_le_bytes ((w &&& 4294967295#u64) ||| i7)).val[k]'hk1).val < 2 ^ j :=
        lt_of_lt_of_le (by scalar_tac : ((core.num.U64.to_le_bytes ((w &&& 4294967295#u64) ||| i7)).val[k]'hk1).val < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : (((core.num.U64.to_le_bytes w).val.take 4 ++ u32ToBeBytes h)[k]'hk2).val < 2 ^ j :=
        lt_of_lt_of_le (by scalar_tac : (((core.num.U64.to_le_bytes w).val.take 4 ++ u32ToBeBytes h)[k]'hk2).val < 2 ^ 8)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2]

private theorem load_spec (bytes : Slice U8) (words : Slice U64)
    (hbl : bytes.val.length = 8 * words.val.length) :
    ∃ (out : Slice U64) (hout_len : out.val.length = words.val.length),
      slh_dsa.hashes.shake.load bytes words = ok out ∧
      ∀ (k : Nat) (hk : k < words.val.length),
        out.val[k]'(by omega) = u64FromLe8 bytes.val (8 * k) (by omega) := by
  unfold slh_dsa.hashes.shake.load lift core.cmp.impls.OrdUsize.min Aeneas.Std.Mono.range_into_iter
  have hdiv : (Slice.len bytes / 8#usize : Result Usize) = ok (Slice.len words) := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := Slice.len bytes / 8#usize) (P := fun u => u.val = words.val.length)
      (by step; simp [Slice.len] at *; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq (by simpa [Slice.len] using huv)
  dsimp only
  rw [hdiv, bind_ok]
  have hmin : (if Slice.len words < Slice.len words then Slice.len words else Slice.len words) = Slice.len words := by
    split_ifs <;> rfl
  rw [hmin, bind_ok, bind_ok]
  have hloop : ∀ (rem : Nat) (s : Usize) (cur : Slice U64),
      (hsr : s.val + rem = words.val.length) →
      (hcl : cur.val.length = words.val.length) →
      (∀ (k : Nat) (hk : k < s.val), cur.val[k]'(by omega) = u64FromLe8 bytes.val (8 * k) (by omega)) →
      ∃ (out : Slice U64) (hout_len : out.val.length = words.val.length),
        slh_dsa.hashes.shake.load_loop { start := s, «end» := Slice.len words } bytes cur = ok out ∧
        ∀ (k : Nat) (hk : k < words.val.length),
          out.val[k]'(by omega) = u64FromLe8 bytes.val (8 * k) (by omega) := by
    intro rem
    induction rem with
    | zero =>
      intro s cur hsr hcl hinv
      refine ⟨cur, hcl, ?_, fun k hk => hinv k (by omega)⟩
      unfold slh_dsa.hashes.shake.load_loop
      apply loop_step_done; dsimp only
      unfold slh_dsa.hashes.shake.load_loop.body
      rw [range_next_none (by simp [Slice.len]; omega), bind_ok_pair]
    | succ rem ih =>
      intro s cur hsr hcl hinv
      have hs_lt : s.val < words.val.length := by omega
      have h8s : 8 * s.val + 8 ≤ bytes.val.length := by omega
      have hoff_max : 8 * s.val + 7 ≤ Usize.max := by scalar_tac
      have hs1_max : s.val + 1 ≤ Usize.max := by scalar_tac
      obtain ⟨off, hoff, hoff_val⟩ := of_wp (e := s * 8#usize) (P := fun u => u.val = 8 * s.val)
        (by step; omega)
      have hb0 : Slice.index_usize bytes off = ok (bytes.val[8 * s.val]'(by omega)) := by
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize bytes off)
          (P := fun v => v = bytes.val[off.val]'(by omega)) (by step; assumption)
        rw [hv, hvv]; simp [hoff_val]
      have hb_idx : ∀ (d : Usize) (hd : d.val < 8),
          ∃ (idx : Usize), (off + d : Result Usize) = ok idx ∧
            Slice.index_usize bytes idx = ok (bytes.val[8 * s.val + d.val]'(by omega)) := by
        intro d hd
        obtain ⟨idx, hidx, hidx_val⟩ := of_wp (e := off + d)
          (P := fun u => u.val = 8 * s.val + d.val) (by step; omega)
        refine ⟨idx, hidx, ?_⟩
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize bytes idx)
          (P := fun v => v = bytes.val[idx.val]'(by omega)) (by step; assumption)
        rw [hv, hvv]; simp [hidx_val]
      set w := u64FromLe8 bytes.val (8 * s.val) (by omega)
      obtain ⟨out, hout_len, hout, hout_eq⟩ :=
        ih ⟨BitVec.ofNat _ (s.val + 1)⟩ (cur.set s w)
          (by rw [usize_mk_val _ hs1_max]; omega)
          (by simp [hcl])
          (by
            intro k hk
            rw [usize_mk_val _ hs1_max] at hk
            by_cases hks : k = s.val
            · subst hks
              simp [Slice.set, Slice.setAtNat, List.getElem_set_self, w]
            · rw [show (cur.set s w).val[k]'(by simp [hcl]; omega) = cur.val[k]'(by omega) by
                simp [Slice.set, Slice.setAtNat, List.getElem_set_ne (Ne.symm hks)]]
              exact hinv k (by omega))
      refine ⟨out, hout_len, ?_, hout_eq⟩
      unfold slh_dsa.hashes.shake.load_loop
      apply loop_step_cont (a' := ({ start := ⟨BitVec.ofNat _ (s.val + 1)⟩, «end» := Slice.len words }, cur.set s w))
      · dsimp only
        unfold slh_dsa.hashes.shake.load_loop.body
        rw [range_next_some (by simp [Slice.len]; omega), bind_ok_pair]; dsimp only; rw [hoff, bind_ok]
        obtain ⟨idx1, h1a, h1b⟩ := hb_idx 1#usize (by decide)
        obtain ⟨idx2, h2a, h2b⟩ := hb_idx 2#usize (by decide)
        obtain ⟨idx3, h3a, h3b⟩ := hb_idx 3#usize (by decide)
        obtain ⟨idx4, h4a, h4b⟩ := hb_idx 4#usize (by decide)
        obtain ⟨idx5, h5a, h5b⟩ := hb_idx 5#usize (by decide)
        obtain ⟨idx6, h6a, h6b⟩ := hb_idx 6#usize (by decide)
        obtain ⟨idx7, h7a, h7b⟩ := hb_idx 7#usize (by decide)
        rw [hb0, bind_ok, h1a, bind_ok, h1b, bind_ok, h2a, bind_ok, h2b, bind_ok,
            h3a, bind_ok, h3b, bind_ok, h4a, bind_ok, h4b, bind_ok,
            h5a, bind_ok, h5b, bind_ok, h6a, bind_ok, h6b, bind_ok,
            h7a, bind_ok, h7b, bind_ok]
        unfold lift
        rw [bind_ok]
        have hmut : Slice.index_mut_usize cur s = ok (cur.val[s.val]'(by omega), fun x => cur.set s x) := by
          unfold Slice.index_mut_usize
          have hidx : Slice.index_usize cur s = ok (cur.val[s.val]'(by omega)) := by
            obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize cur s)
              (P := fun v => v = cur.val[s.val]'(by omega)) (by step; assumption)
            rw [hv, hvv]
          rw [hidx]; simp
        rw [hmut, bind_ok_pair]
        rfl
      · exact hout
  exact hloop words.val.length 0#usize words (by simp) rfl (by intro k hk; simp at hk)

private theorem store_2_spec (words : Slice U64) (bytes : Slice U8)
    (hw : words.val.length = 2) (hb : bytes.val.length = 16) :
    ∃ out : Slice U8,
      slh_dsa.hashes.shake.store words bytes = ok out ∧
      out.val = (core.num.U64.to_le_bytes (words.val[0]'(by omega))).val ++
                (core.num.U64.to_le_bytes (words.val[1]'(by omega))).val := by
  unfold slh_dsa.hashes.shake.store lift core.cmp.impls.OrdUsize.min Aeneas.Std.Mono.range_into_iter
  have hlen_w : Slice.len words = 2#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hw])
  have hlen_b : Slice.len bytes = 16#usize := UScalar.eq_of_val_eq (by simp [Slice.len, hb])
  have hdiv : (16#usize / 8#usize : Result Usize) = ok 2#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 16#usize / 8#usize) (P := fun u => u.val = 2) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  rw [hlen_w, hlen_b]; dsimp only; rw [hdiv, bind_ok]
  have hmin : (if (2#usize : Usize) < 2#usize then (2#usize : Usize) else 2#usize) = 2#usize := by
    split_ifs <;> rfl
  rw [hmin, bind_ok, bind_ok]
  set b0 := (core.num.U64.to_le_bytes (words.val[0]'(by omega))).val
  set b1 := (core.num.U64.to_le_bytes (words.val[1]'(by omega))).val
  have hb0_len : b0.length = 8 := (core.num.U64.to_le_bytes _).property
  have hb1_len : b1.length = 8 := (core.num.U64.to_le_bytes _).property
  have hstep0 : ∃ s1 : Slice U8,
      slh_dsa.hashes.shake.store_loop.body words { start := 0#usize, «end» := 2#usize } bytes =
        ok (cont ({ start := 1#usize, «end» := 2#usize }, s1)) ∧
      s1.val = b0 ++ bytes.val.drop 8 := by
    obtain ⟨r, hr, s1, hr_eq, hs1_v⟩ := of_wp
      (e := slh_dsa.hashes.shake.store_loop.body words { start := 0#usize, «end» := 2#usize } bytes)
      (P := fun r => ∃ s1 : Slice U8, r = cont ({ start := 1#usize, «end» := 2#usize }, s1) ∧ s1.val = b0 ++ bytes.val.drop 8) (by
        unfold slh_dsa.hashes.shake.store_loop.body
          Aeneas.Std.Mono.slice_index_mut_range Aeneas.Std.Mono.slice_copy_from_slice lift
        rw [range_next_some (by decide), bind_ok_pair]
        step*
        refine ⟨slice_index_mut_range_back s2, ?_, ?_⟩
        · congr 1; congr 1; congr 1
          exact UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; simp)
        · simp_all [Slice.setSlice!, List.setSlice!, b0])
    exact ⟨s1, by rw [hr, hr_eq], hs1_v⟩
  obtain ⟨s1, hs1, hs1_val⟩ := hstep0
  have hs1_len : s1.val.length = 16 := by rw [hs1_val, List.length_append, hb0_len, List.length_drop, hb]
  have hstep1 : ∃ s2 : Slice U8,
      slh_dsa.hashes.shake.store_loop.body words { start := 1#usize, «end» := 2#usize } s1 =
        ok (cont ({ start := 2#usize, «end» := 2#usize }, s2)) ∧
      s2.val = b0 ++ b1 := by
    obtain ⟨r, hr, s2, hr_eq, hs2_v⟩ := of_wp
      (e := slh_dsa.hashes.shake.store_loop.body words { start := 1#usize, «end» := 2#usize } s1)
      (P := fun r => ∃ s2 : Slice U8, r = cont ({ start := 2#usize, «end» := 2#usize }, s2) ∧ s2.val = b0 ++ b1) (by
        unfold slh_dsa.hashes.shake.store_loop.body
          Aeneas.Std.Mono.slice_index_mut_range Aeneas.Std.Mono.slice_copy_from_slice lift
        rw [range_next_some (by decide), bind_ok_pair]
        step*
        refine ⟨slice_index_mut_range_back s2, ?_, ?_⟩
        · congr 1; congr 1; congr 1
          exact UScalar.eq_of_val_eq (by rw [usize_mk_val ((1#usize : Usize).val + 1) (by scalar_tac)]; simp)
        · simp_all [Slice.setSlice!, List.setSlice!, b0, b1])
    exact ⟨s2, by rw [hr, hr_eq], hs2_v⟩
  obtain ⟨s2, hs2, hs2_val⟩ := hstep1
  refine ⟨s2, ?_, hs2_val⟩
  unfold slh_dsa.hashes.shake.store_loop
  apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, s1)) hs1
  apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, s2)) hs2
  apply loop_step_done; dsimp only
  unfold slh_dsa.hashes.shake.store_loop.body
  rw [range_next_none (by decide), bind_ok_pair]

private theorem template_splat_spec (pk_seed : Array U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht) :
    ∃ block : Array (Array U64 1#usize) 17#usize,
      (do
        let a ← slh_dsa.hashes.shake.template ht.pk_seed 2#usize 2#usize
        slh_dsa.hashes.shake.splat a) = ok block ∧
      (block.val[0]'(by simp)).val[0]'(by simp) = u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide) ∧
      (block.val[1]'(by simp)).val[0]'(by simp) = u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide) := by
  have htmpl : ∃ a : Array U64 25#usize,
      slh_dsa.hashes.shake.template ht.pk_seed 2#usize 2#usize = ok a ∧
      a.val[0]'(by simp) = u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide) ∧
      a.val[1]'(by simp) = u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide) := by
    obtain ⟨a, ha, ha0, ha1⟩ := of_wp (e := slh_dsa.hashes.shake.template ht.pk_seed 2#usize 2#usize)
      (P := fun a =>
        a.val[0]'(by simp) = u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide) ∧
        a.val[1]'(by simp) = u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide)) (by
      unfold slh_dsa.hashes.shake.template slh_dsa.hashes.shake.ADRS slh_dsa.hashes.shake.RATE
        Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default Aeneas.Std.Mono.instMonoDefaultArray
        Aeneas.Std.Mono.array_index_mut_range_to Aeneas.Std.Mono.slice_index_mut_range_to
        Aeneas.Std.Mono.array_index_range_to Aeneas.Std.Mono.slice_index_range_to
        Aeneas.Std.Mono.slice_copy_from_slice lift
      simp only [Aeneas.Std.Mono.MonoDefault.default, Array.to_slice_mut]
      step*
      rcases x with ⟨sub, back⟩
      step*
      constructor
      · simp_all [ShakeSuiteInv, List.setSlice!]
      · simp_all [ShakeSuiteInv, List.setSlice!])
    exact ⟨a, ha, ha0, ha1⟩
  obtain ⟨a, ha, ha0, ha1⟩ := htmpl
  have hsplat : ∃ block : Array (Array U64 1#usize) 17#usize,
      slh_dsa.hashes.shake.splat a = ok block ∧
      ∀ (i : Nat) (hi : i < 17),
        (block.val[i]'(by simp; exact hi)).val[0]'(by simp) = a.val[i]'(by simp; omega) := by
    unfold slh_dsa.hashes.shake.splat slh_dsa.hashes.shake.RATE
      Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
      Aeneas.Std.Mono.instMonoDefaultArray
      Aeneas.Std.Mono.range_into_iter
    simp only [Aeneas.Std.Mono.MonoDefault.default, bind_ok]
    have hloop : ∀ (rem : Nat) (s : Usize) (cur : Array (Array U64 1#usize) 17#usize),
        (hsr : s.val + rem = 17) →
        (∀ (j : Nat) (hj : j < s.val),
          (cur.val[j]'(by simp; omega)).val[0]'(by simp) = a.val[j]'(by simp; omega)) →
        ∃ block : Array (Array U64 1#usize) 17#usize,
          slh_dsa.hashes.shake.splat_loop0 { start := s, «end» := 17#usize } a cur = ok block ∧
          ∀ (j : Nat) (hj : j < 17),
            (block.val[j]'(by simp; exact hj)).val[0]'(by simp) = a.val[j]'(by simp; omega) := by
      intro rem
      induction rem with
      | zero =>
        intro s cur hsr hinv_cur
        refine ⟨cur, ?_, fun j hj => hinv_cur j (by omega)⟩
        unfold slh_dsa.hashes.shake.splat_loop0
        apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.splat_loop0.body
        rw [range_next_none (by scalar_tac), bind_ok_pair]
      | succ rem ih =>
        intro s cur hsr hinv_cur
        have hs_lt : s.val < 17 := by omega
        have hs1_max : s.val + 1 ≤ Usize.max := by scalar_tac
        set ai := a.val[s.val]'(by simp; omega)
        set lane1 : Array U64 1#usize := (cur.val[s.val]'(by simp; omega)).set 0#usize ai
        set cur1 : Array (Array U64 1#usize) 17#usize := cur.set s lane1
        have hinner : slh_dsa.hashes.shake.splat_loop0_loop0
            { start := 0#usize, «end» := 1#usize } a cur s = ok cur1 := by
          unfold slh_dsa.hashes.shake.splat_loop0_loop0
          apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, cur1))
          · dsimp only
            unfold slh_dsa.hashes.shake.splat_loop0_loop0.body
            rw [range_next_some (by decide), bind_ok_pair]; dsimp only
            have hidx_a : Array.index_usize a s = ok ai := by
              obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize a s) (P := fun v => v = ai) (by step; assumption)
              rw [hv, hvv]
            have hmut_b : Array.index_mut_usize cur s = ok (cur.val[s.val]'(by simp; omega), fun x => cur.set s x) := by
              unfold Array.index_mut_usize
              have hidx : Array.index_usize cur s = ok (cur.val[s.val]'(by simp; omega)) := by
                obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize cur s)
                  (P := fun v => v = cur.val[s.val]'(by simp; omega)) (by step; assumption)
                rw [hv, hvv]
              rw [hidx]; simp
            have hmut_l : Aeneas.Std.Mono.ha_index_mut_usize (cur.val[s.val]'(by simp; omega)) 0#usize =
                ok ((cur.val[s.val]'(by simp; omega)).val[0]'(by simp), fun x => (cur.val[s.val]'(by simp; omega)).set 0#usize x) := by
              unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
              have hidx : Array.index_usize (cur.val[s.val]'(by simp; omega)) 0#usize =
                  ok ((cur.val[s.val]'(by simp; omega)).val[0]'(by simp)) := by
                obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize (cur.val[s.val]'(by simp; omega)) 0#usize)
                  (P := fun v => v = (cur.val[s.val]'(by simp; omega)).val[0]'(by simp)) (by step; assumption)
                rw [hv, hvv]
              rw [hidx]; simp
            rw [hidx_a, bind_ok, hmut_b, bind_ok_pair, hmut_l, bind_ok_pair]
            congr 1; congr 1; congr 1; congr 1; exact UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; simp)
          · apply loop_step_done; dsimp only
            unfold slh_dsa.hashes.shake.splat_loop0_loop0.body
            rw [range_next_none (by decide), bind_ok_pair]
        obtain ⟨block, hblock, hblock_eq⟩ := ih ⟨BitVec.ofNat _ (s.val + 1)⟩ cur1
          (by rw [usize_mk_val _ hs1_max]; omega)
          (by
            intro j hj
            rw [usize_mk_val _ hs1_max] at hj
            by_cases hjs : j = s.val
            · subst hjs
              simp [cur1, lane1, List.getElem_set_self, ai]
            · have hget : cur1.val[j]'(by simp; omega) = cur.val[j]'(by simp; omega) := by
                simp [cur1, List.getElem_set_ne (Ne.symm hjs)]
              rw [hget]; exact hinv_cur j (by omega))
        refine ⟨block, ?_, hblock_eq⟩
        unfold slh_dsa.hashes.shake.splat_loop0
        apply loop_step_cont (a' := ({ start := ⟨BitVec.ofNat _ (s.val + 1)⟩, «end» := 17#usize }, cur1))
        · dsimp only
          unfold slh_dsa.hashes.shake.splat_loop0.body Aeneas.Std.Mono.range_into_iter
            typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE
          rw [range_next_some hs_lt, bind_ok_pair]; dsimp only; rw [bind_ok, hinner, bind_ok]
        · exact hblock
    exact hloop 17 0#usize _ (by simp) (by intro j hj; simp at hj)
  obtain ⟨block, hblock, hblock_eq⟩ := hsplat
  refine ⟨block, by rw [ha, bind_ok, hblock], ?_, ?_⟩
  · rw [hblock_eq 0 (by decide), ha0]
  · rw [hblock_eq 1 (by decide), ha1]

private def blockWordsBytes (block : Array (Array U64 1#usize) 17#usize) (n : Nat) (_hn : n ≤ 17) : List U8 :=
  (List.range n).flatMap (fun i =>
    if hi : i < 17 then (core.num.U64.to_le_bytes ((block.val[i]'(by simp; exact hi)).val[0]'(by simp))).val else [])

private theorem blockWordsBytes_succ (block : Array (Array U64 1#usize) 17#usize) (n : Nat) (hn : n < 17) :
    blockWordsBytes block (n + 1) (by omega) =
      blockWordsBytes block n (by omega) ++
      (core.num.U64.to_le_bytes ((block.val[n]'(by simp; exact hn)).val[0]'(by simp))).val := by
  unfold blockWordsBytes
  rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]; simp only [hn, ↓reduceDIte]

private theorem run_first_block_8_spec (block : Array (Array U64 1#usize) 17#usize)
    (out_digest : Slice (Array U64 1#usize)) (hdlen : out_digest.val.length = 4) :
    ∃ (out : Slice (Array U64 1#usize)) (hout_len : out.val.length = 4),
      slh_dsa.hashes.shake.run_first_block block 8#usize out_digest = ok out ∧
      listU8ToByteArray
        ((core.num.U64.to_le_bytes ((out.val[0]'(by omega)).val[0]'(by simp))).val ++
         (core.num.U64.to_le_bytes ((out.val[1]'(by omega)).val[0]'(by simp))).val) =
        VCVio.Algorithms.Keccak.shake256 (listU8ToByteArray (blockWordsBytes block 8 (by decide))) 16 := by
  unfold slh_dsa.hashes.shake.run_first_block
    typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE
    Aeneas.Std.Mono.range_into_iter
  rw [bind_ok]
  -- Absorb loop for 0..8
  obtain ⟨h0, hh0, hh0_inv⟩ := shake256_default_spec
  have habsorb : ∀ (rem : Nat) (s : Usize) (hasher : _root_.slh_dsa_extract_harness.shake.Shake),
      (hsr : s.val + rem = 8) →
      Shake256AbsorbingInv (listU8ToByteArray (blockWordsBytes block s.val (by omega))) hasher →
      ∃ h_end : _root_.slh_dsa_extract_harness.shake.Shake,
        slh_dsa.hashes.shake.run_first_block_loop0_loop0 { start := s, «end» := 8#usize } block 0#usize hasher = ok h_end ∧
        Shake256AbsorbingInv (listU8ToByteArray (blockWordsBytes block 8 (by decide))) h_end := by
    intro rem
    induction rem with
    | zero =>
      intro s hasher hsr hinv_h
      have hs8 : s.val = 8 := by omega
      refine ⟨hasher, ?_, by simpa [hs8] using hinv_h⟩
      unfold slh_dsa.hashes.shake.run_first_block_loop0_loop0
      apply loop_step_done; dsimp only
      unfold slh_dsa.hashes.shake.run_first_block_loop0_loop0.body
      rw [range_next_none (by scalar_tac), bind_ok_pair]
    | succ rem ih =>
      intro s hasher hsr hinv_h
      have hs_lt : s.val < 8 := by omega
      have hs1_le : s.val + 1 ≤ Usize.max := by scalar_tac
      set w := (block.val[s.val]'(by simp; omega)).val[0]'(by simp)
      set a1 := core.num.U64.to_le_bytes w
      obtain ⟨h1, hh1, hh1_inv⟩ := shake256_update_spec hinv_h (Array.to_slice a1)
      have hh1_inv' : Shake256AbsorbingInv (listU8ToByteArray (blockWordsBytes block (s.val + 1) (by omega))) h1 := by
        rw [blockWordsBytes_succ block s.val (by omega)]
        simpa [listU8ToByteArray_append, Array.to_slice, Slice.from_val, a1, w] using hh1_inv
      set s_next : Usize := ⟨BitVec.ofNat _ (s.val + 1)⟩
      have hs_next : s_next.val = s.val + 1 := usize_mk_val (s.val + 1) hs1_le
      obtain ⟨h_end, hh_end, hh_end_inv⟩ :=
        ih s_next h1
          (by rw [hs_next]; omega)
          (by simpa [hs_next] using hh1_inv')
      refine ⟨h_end, ?_, hh_end_inv⟩
      unfold slh_dsa.hashes.shake.run_first_block_loop0_loop0
      apply loop_step_cont (a' := ({ start := s_next, «end» := 8#usize }, h1))
      · dsimp only
        unfold slh_dsa.hashes.shake.run_first_block_loop0_loop0.body
          Aeneas.Std.Mono.ha_index_usize lift
        rw [range_next_some (by scalar_tac), bind_ok_pair]; dsimp only
        have hidx1 : Array.index_usize block s = ok (block.val[s.val]'(by simp; omega)) := by
          obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize block s)
            (P := fun v => v = block.val[s.val]'(by simp; omega)) (by step; assumption)
          rw [hv, hvv]
        have hidx2 : Array.index_usize (block.val[s.val]'(by simp; omega)) 0#usize = ok w := by
          obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize (block.val[s.val]'(by simp; omega)) 0#usize)
            (P := fun v => v = w) (by step; assumption)
          rw [hv, hvv]
        rw [hidx1, bind_ok, hidx2, bind_ok, bind_ok, bind_ok, hh1, bind_ok]
      · exact hh_end
  obtain ⟨h8, hh8, hh8_inv⟩ := habsorb 8 0#usize h0 (by simp)
    (by
      have hempty : listU8ToByteArray (blockWordsBytes block 0 (by decide)) = ByteArray.empty := by
        unfold blockWordsBytes listU8ToByteArray; rfl
      simpa [hempty] using hh0_inv)
  -- Finalize into 16 bytes of out : Array U8 32
  set out0 : Array U8 32#usize := Array.repeat 32#usize 0#u8
  obtain ⟨⟨sub0, back0⟩, hsub0, hsub0_val, hback0⟩ :
      ∃ p : Slice U8 × (Slice U8 → Array U8 32#usize),
        Aeneas.Std.Mono.array_index_mut_range_to out0 { «end» := 16#usize } = ok p ∧
        p.1.val = out0.val.take 16 ∧
        ∀ s' : Slice U8, s'.val.length = 16 → (p.2 s').val = s'.val ++ out0.val.drop 16 := by
    obtain ⟨⟨sub0, back0⟩, hsub0, h1, h2⟩ := of_wp
      (e := Aeneas.Std.Mono.array_index_mut_range_to out0 { «end» := 16#usize })
      (P := fun (p : Slice U8 × (Slice U8 → Array U8 32#usize)) =>
        p.1.val = out0.val.take 16 ∧
        ∀ s' : Slice U8, s'.val.length = 16 → (p.2 s').val = s'.val ++ out0.val.drop 16) (by
      unfold Aeneas.Std.Mono.array_index_mut_range_to Aeneas.Std.Mono.slice_index_mut_range_to
      simp only [Array.to_slice_mut]
      step*
      constructor
      · rw [sub_post]; simp [List.slice, out0]
      · intro s' hs'
        simp [Array.from_slice, sub_post2, List.setSlice!, hs', out0])
    exact ⟨⟨sub0, back0⟩, hsub0, h1, h2⟩
  have hsub0_len : sub0.val.length = 16 := by rw [hsub0_val]; simp [out0]
  obtain ⟨s_out, hs_out, hs_out_len, hs_out_eq⟩ := shake256_finalize_xof_into_spec hh8_inv sub0
  -- Let's step through run_first_block_loop0 (1 iteration: l = 0)
  have hmul16 : (2#usize * 8#usize : Result Usize) = ok 16#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 2#usize * 8#usize) (P := fun u => u.val = 16) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  -- Evaluate the 2-iteration read-back loop (i = 0, i = 1)
  have hs_out_len16 : s_out.val.length = 16 := by rw [hs_out_len, hsub0_len]
  set out1 : Array U8 32#usize := back0 s_out
  have hout1_val : out1.val = s_out.val ++ out0.val.drop 16 := hback0 s_out hs_out_len16
  set w0 := u64FromLe8 out1.val 0 (by rw [out1.property]; decide)
  set w1 := u64FromLe8 out1.val 8 (by rw [out1.property]; decide)
  set d1 : Slice (Array U64 1#usize) :=
    out_digest.set 0#usize ((out_digest.val[0]'(by omega)).set 0#usize w0)
  set d2 : Slice (Array U64 1#usize) :=
    d1.set 1#usize ((d1.val[1]'(by simp [d1, hdlen])).set 0#usize w1)
  have hloop1_step : ∀ (idx : Usize) (cur : Slice (Array U64 1#usize))
      (hidx : idx.val < 2) (hcl : cur.val.length = 4),
      slh_dsa.hashes.shake.run_first_block_loop0_loop1.body 0#usize out1
        { start := idx, «end» := 2#usize } cur =
        ok (cont ({ start := ⟨BitVec.ofNat _ (idx.val + 1)⟩, «end» := 2#usize },
          cur.set idx ((cur.val[idx.val]'(by omega)).set 0#usize
            (u64FromLe8 out1.val (8 * idx.val) (by rw [out1.property]; simp; omega))))) := by
    intro idx cur hidx hcl
    unfold slh_dsa.hashes.shake.run_first_block_loop0_loop1.body
    rw [range_next_some (by scalar_tac), bind_ok_pair]; dsimp only
    obtain ⟨off, hoff, hoff_val⟩ := of_wp (e := idx * 8#usize) (P := fun u => u.val = 8 * idx.val) (by step; omega)
    rw [hoff, bind_ok]
    have h0' : Array.index_usize out1 off = ok (out1.val[8 * idx.val]'(by rw [out1.property]; simp; omega)) := by
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize out1 off)
        (P := fun v => v = out1.val[off.val]'(by rw [out1.property]; simp; omega)) (by step; assumption)
      rw [hv, hvv]; simp [hoff_val]
    have ha_idx : ∀ (d : Usize) (hd : d.val < 8),
        ∃ (j : Usize), (off + d : Result Usize) = ok j ∧
          Array.index_usize out1 j = ok (out1.val[8 * idx.val + d.val]'(by rw [out1.property]; simp; omega)) := by
      intro d hd
      obtain ⟨j, hj, hj_val⟩ := of_wp (e := off + d)
        (P := fun u => u.val = 8 * idx.val + d.val) (by step; omega)
      refine ⟨j, hj, ?_⟩
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize out1 j)
        (P := fun v => v = out1.val[j.val]'(by rw [out1.property]; simp; omega)) (by step; assumption)
      rw [hv, hvv]; simp [hj_val]
    obtain ⟨j1, h1a, h1b⟩ := ha_idx 1#usize (by decide)
    obtain ⟨j2, h2a, h2b⟩ := ha_idx 2#usize (by decide)
    obtain ⟨j3, h3a, h3b⟩ := ha_idx 3#usize (by decide)
    obtain ⟨j4, h4a, h4b⟩ := ha_idx 4#usize (by decide)
    obtain ⟨j5, h5a, h5b⟩ := ha_idx 5#usize (by decide)
    obtain ⟨j6, h6a, h6b⟩ := ha_idx 6#usize (by decide)
    obtain ⟨j7, h7a, h7b⟩ := ha_idx 7#usize (by decide)
    rw [h0', bind_ok, h1a, bind_ok, h1b, bind_ok, h2a, bind_ok, h2b, bind_ok,
        h3a, bind_ok, h3b, bind_ok, h4a, bind_ok, h4b, bind_ok,
        h5a, bind_ok, h5b, bind_ok, h6a, bind_ok, h6b, bind_ok,
        h7a, bind_ok, h7b, bind_ok]
    unfold lift; rw [bind_ok]
    have hmut_d : Slice.index_mut_usize cur idx = ok (cur.val[idx.val]'(by omega), fun x => cur.set idx x) := by
      unfold Slice.index_mut_usize
      have hi : Slice.index_usize cur idx = ok (cur.val[idx.val]'(by omega)) := by
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize cur idx)
          (P := fun v => v = cur.val[idx.val]'(by omega)) (by step; assumption)
        rw [hv, hvv]
      rw [hi]; simp
    have hmut_l : Aeneas.Std.Mono.ha_index_mut_usize (cur.val[idx.val]'(by omega)) 0#usize =
        ok ((cur.val[idx.val]'(by omega)).val[0]'(by simp), fun x => (cur.val[idx.val]'(by omega)).set 0#usize x) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
      have hi : Array.index_usize (cur.val[idx.val]'(by omega)) 0#usize =
          ok ((cur.val[idx.val]'(by omega)).val[0]'(by simp)) := by
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize (cur.val[idx.val]'(by omega)) 0#usize)
          (P := fun v => v = (cur.val[idx.val]'(by omega)).val[0]'(by simp)) (by step; assumption)
        rw [hv, hvv]
      rw [hi]; simp
    rw [hmut_d, bind_ok_pair, hmut_l, bind_ok_pair]
    rfl
  have hloop1 : slh_dsa.hashes.shake.run_first_block_loop0_loop1
      { start := 0#usize, «end» := 2#usize } out_digest 0#usize out1 = ok d2 := by
    unfold slh_dsa.hashes.shake.run_first_block_loop0_loop1
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, d1))
    · have h1 : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
        UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; simp)
      have hs := hloop1_step 0#usize out_digest (by decide) hdlen
      rw [h1] at hs; exact hs
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, d2))
      · have h2 : (⟨BitVec.ofNat _ ((1#usize : Usize).val + 1)⟩ : Usize) = 2#usize :=
          UScalar.eq_of_val_eq (by rw [usize_mk_val ((1#usize : Usize).val + 1) (by scalar_tac)]; simp)
        have hs := hloop1_step 1#usize d1 (by decide) (by simp [d1, hdlen])
        rw [h2] at hs; exact hs
      · apply loop_step_done; dsimp only
        unfold slh_dsa.hashes.shake.run_first_block_loop0_loop1.body
        rw [range_next_none (by decide), bind_ok_pair]
  refine ⟨d2, by simp [d2, d1, hdlen], ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.run_first_block_loop0
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, d2))
    · dsimp only
      unfold slh_dsa.hashes.shake.run_first_block_loop0.body Aeneas.Std.Mono.range_into_iter
      rw [range_next_some (by decide), bind_ok_pair]; dsimp only
      rw [hh0, bind_ok, bind_ok, hh8, bind_ok, hmul16, bind_ok]
      rw [hsub0, bind_ok_pair, hs_out, bind_ok, bind_ok, hloop1, bind_ok]
      congr 1; congr 1; congr 1; congr 1; exact UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; simp)
    · apply loop_step_done; dsimp only
      unfold slh_dsa.hashes.shake.run_first_block_loop0.body
      rw [range_next_none (by decide), bind_ok_pair]
  · -- Show d2[0][0] and d2[1][0] reconstruct s_out
    have hd2_0 : (d2.val[0]'(by simp [d2, d1, hdlen])).val[0]'(by simp) = w0 := by
      simp [d2, d1, Slice.set_val_eq, Array.set_val_eq]
    have hd2_1 : (d2.val[1]'(by simp [d2, d1, hdlen])).val[0]'(by simp) = w1 := by
      simp [d2, d1, Slice.set_val_eq, Array.set_val_eq]
    rw [hd2_0, hd2_1]
    have hw0_eq : (core.num.U64.to_le_bytes w0).val = s_out.val.take 8 := by
      have h := u64_to_le_bytes_from_le_bytes_list (s_out.val.take 8) (by simp [hs_out_len16])
      have htake : u64FromLe8 (s_out.val.take 8) 0 (by simp [hs_out_len16]) = w0 := by
        unfold w0 u64FromLe8; congr 1; congr 1
        simp [hout1_val, List.getElem_append_left, hs_out_len16]
      rw [← htake]; exact h
    have hw1_eq : (core.num.U64.to_le_bytes w1).val = s_out.val.drop 8 := by
      have h := u64_to_le_bytes_from_le_bytes_list (s_out.val.drop 8) (by simp [hs_out_len16])
      have hdrop : u64FromLe8 (s_out.val.drop 8) 0 (by simp [hs_out_len16]) = w1 := by
        unfold w1 u64FromLe8; congr 1; congr 1
        simp [hout1_val, List.getElem_append_left, hs_out_len16]
      rw [← hdrop]; exact h
    rw [hw0_eq, hw1_eq, List.take_append_drop]
    simpa [hsub0_len] using hs_out_eq


/-! ## WOTS+ Chain Scheduler (`f_chains`) Refinement -/

theorem chain_step_front {p : Params} (prims : SLHDSA.Primitives p) (pkSeed : prims.PkSeed)
    (adrs : SLHDSA.Adrs) (x : prims.Y) (i s : Nat) :
    SLHDSA.chain prims pkSeed adrs x i (s + 1) =
      SLHDSA.chain prims pkSeed adrs (prims.F pkSeed (adrs.setHashAddress i) x) (i + 1) s := by
  induction s with
  | zero =>
    simp [SLHDSA.chain_succ, SLHDSA.chain_zero]
  | succ s ih =>
    rw [SLHDSA.chain_succ, ih, SLHDSA.chain_succ]
    have hidx : i + (s + 1) = (i + 1) + s := by omega
    rw [hidx]

private abbrev shake128sPrims : SLHDSA.Primitives FipsParameterSet.SLHDSA_SHAKE_128s.params :=
  SLHDSA.Concrete.approvedPrimitives .SLHDSA_SHAKE_128s

private def listU8ToBytes16 (xs : List U8) (h : xs.length = 16) : Bytes 16 :=
  Vector.mk (xs.map u8ToByte).toArray (by simp [h])

private theorem bytesToByteArray_listU8ToBytes16 (xs : List U8) (h : xs.length = 16) :
    bytesToByteArray (listU8ToBytes16 xs h) = listU8ToByteArray xs := by
  unfold bytesToByteArray listU8ToBytes16 listU8ToByteArray
  apply ByteArray.ext
  simp [u8ToVcvio_eq_u8ToByte]

private theorem bytesToByteArray_arrayToBytes (a : Array U8 16#usize) :
    bytesToByteArray (arrayToBytes a) = listU8ToByteArray a.val := by
  unfold bytesToByteArray arrayToBytes listU8ToByteArray
  apply ByteArray.ext
  simp [u8ToVcvio_eq_u8ToByte]

private theorem bytes16_eq_of_ba {x y : Bytes 16} (h : bytesToByteArray x = bytesToByteArray y) :
    x = y := by
  apply Vector.ext
  intro i hi
  have hd := congrArg (fun b => b.data[i]?) h
  unfold bytesToByteArray at hd
  simp only [Array.getElem?_eq_getElem (by simp [hi] : i < x.toArray.size),
    Array.getElem?_eq_getElem (by simp [hi] : i < y.toArray.size), Option.some.injEq] at hd
  exact hd

private theorem adrs_toBytesBE_length (n k : Nat) : (Adrs.toBytesBE n k).length = k := by
  unfold Adrs.toBytesBE
  simp

private theorem adrs_setChain_setHash_bytes (v : Adrs) (ch h : Nat) (hh : h < 2 ^ 32) :
    shakeAddress ((v.setChainAddress ch).setHashAddress h) =
      ByteArray.mk (((shakeAddress (v.setChainAddress ch)).data.toList.take 28 ++
        (u32ToBeBytes ⟨BitVec.ofNat 32 h⟩).map u8ToVcvio).toArray) := by
  unfold shakeAddress Adrs.toBytes Adrs.setChainAddress Adrs.setHashAddress
  apply ByteArray.ext
  dsimp only
  congr 1
  have hlen : (Adrs.toBytesBE v.layer 4 ++ Adrs.toBytesBE v.tree 12 ++ Adrs.toBytesBE v.type 4 ++
      Adrs.toBytesBE v.word1 4 ++ Adrs.toBytesBE ch 4).length = 28 := by
    simp
  rw [List.take_left' hlen]
  have hbe : (u32ToBeBytes ⟨BitVec.ofNat 32 h⟩).map u8ToVcvio = Adrs.toBytesBE h 4 := by
    rw [u32ToBeBytes_map_eq, u32_mk_val h hh]
  rw [hbe]

private def chainDone (steps : Slice U32) (w nx j : Nat) (hj : j < steps.length) : Prop :=
  (steps.val[j]'hj).val = 0 ∨ (steps.val[j]'hj).val > w ∨ ((steps.val[j]'hj).val = w ∧ j < nx)

private theorem find_next_chain_inner_spec (steps : Slice U32) (want : U32) (next : Usize)
    (hnext : next.val ≤ steps.length) :
    ∃ next1 : Usize,
      slh_dsa.hashes.shake.find_next_chain_loop0_loop0 steps want next = ok next1 ∧
      next.val ≤ next1.val ∧ next1.val ≤ steps.length ∧
      (∀ j (hj : j < steps.length), next.val ≤ j → j < next1.val →
        (steps.val[j]'hj).val ≠ want.val) ∧
      (∀ (hlt : next1.val < steps.length), (steps.val[next1.val]'hlt).val = want.val) := by
  suffices hgen : ∀ (k : Nat) (nx : Usize) (hnx : nx.val ≤ steps.length),
      steps.length - nx.val = k →
      ∃ next1 : Usize,
        slh_dsa.hashes.shake.find_next_chain_loop0_loop0 steps want nx = ok next1 ∧
        nx.val ≤ next1.val ∧ next1.val ≤ steps.length ∧
        (∀ j (hj : j < steps.length), nx.val ≤ j → j < next1.val →
          (steps.val[j]'hj).val ≠ want.val) ∧
        (∀ (hlt : next1.val < steps.length), (steps.val[next1.val]'hlt).val = want.val) by
    exact hgen (steps.length - next.val) next hnext rfl
  intro k
  induction k with
  | zero =>
    intro nx hnx hk
    have hge : ¬ nx.val < steps.length := by omega
    refine ⟨nx, ?_, le_rfl, hnx, fun _ _ _ _ => by omega, fun _ => by omega⟩
    unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0
    apply loop_step_done
    unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0.body
    have hlt : ¬ nx < Slice.len steps := by simpa [Slice.len] using hge
    simp only [hlt, ↓reduceIte]
  | succ k ih =>
    intro nx hnx hk
    have hlt_nat : nx.val < steps.length := by omega
    have hlt : nx < Slice.len steps := by simpa [Slice.len] using hlt_nat
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize steps nx)
      (P := fun v => v = steps.val[nx.val]'hlt_nat) (by step; assumption)
    by_cases heq : v.val = want.val
    · refine ⟨nx, ?_, le_rfl, hnx, fun _ _ _ _ => by omega, fun _ => by rw [← hvv, heq]⟩
      unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0
      apply loop_step_done
      unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0.body
      have hne : ¬ (v != want) = true := by
        simp only [bne_iff_ne, ne_eq, not_not]
        exact UScalar.eq_of_val_eq heq
      simp only [hlt, ↓reduceIte, hv, bind_ok, hne, Bool.false_eq_true]
    · have hne : (v != want) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro h; exact heq (congrArg UScalar.val h)
      obtain ⟨nx1, hnx1, hnx1_val⟩ := of_wp (e := nx + 1#usize)
        (P := fun u => u.val = nx.val + 1) (by
          have := (Slice.len steps).hBounds
          have hlen : (Slice.len steps).val = steps.length := by simp [Slice.len]
          step; omega)
      obtain ⟨next1, hrest, hle1, hle2, hskip, hfound⟩ := ih nx1 (by omega) (by omega)
      refine ⟨next1, ?_, by omega, hle2, ?_, hfound⟩
      · unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0
        apply loop_step_cont (a' := nx1)
        · unfold slh_dsa.hashes.shake.find_next_chain_loop0_loop0.body
          simp only [hlt, ↓reduceIte, hv, bind_ok, hne, hnx1]
        · exact hrest
      · intro j hj hge_j hlt_j
        by_cases hj0 : j = nx.val
        · subst hj0; rw [← hvv]; exact heq
        · exact hskip j hj (by omega) hlt_j

private theorem find_next_chain_spec (steps : Slice U32) (want : U32) (next : Usize)
    (hnext : next.val ≤ steps.length) :
    ∃ (found : Bool) (want1 : U32) (next1 : Usize),
      slh_dsa.hashes.shake.find_next_chain steps want next = ok (found, want1, next1) ∧
      (found = true →
        0 < want1.val ∧ want1.val ≤ want.val ∧
        ∃ hlt : next1.val < steps.length,
        (steps.val[next1.val]'hlt).val = want1.val ∧
        ¬ chainDone steps want.val next.val next1.val hlt ∧
        (∀ j (hj : j < steps.length),
          chainDone steps want1.val (next1.val + 1) j hj ↔
            (chainDone steps want.val next.val j hj ∨ j = next1.val)) ∧
        want1.val * (steps.length + 1) + (steps.length - (next1.val + 1)) <
          want.val * (steps.length + 1) + (steps.length - next.val)) ∧
      (found = false →
        ∀ j (hj : j < steps.length), chainDone steps want.val next.val j hj) := by
  suffices hgen : ∀ (w : Nat) (want : U32) (next : Usize),
      want.val = w → next.val ≤ steps.length →
      ∃ (found : Bool) (want1 : U32) (next1 : Usize),
        slh_dsa.hashes.shake.find_next_chain_loop0 steps want next = ok (found, want1, next1) ∧
        (found = true →
          0 < want1.val ∧ want1.val ≤ want.val ∧
          ∃ hlt : next1.val < steps.length,
          (steps.val[next1.val]'hlt).val = want1.val ∧
          ¬ chainDone steps want.val next.val next1.val hlt ∧
          (∀ j (hj : j < steps.length),
            chainDone steps want1.val (next1.val + 1) j hj ↔
              (chainDone steps want.val next.val j hj ∨ j = next1.val)) ∧
          want1.val * (steps.length + 1) + (steps.length - (next1.val + 1)) <
            want.val * (steps.length + 1) + (steps.length - next.val)) ∧
        (found = false →
          ∀ j (hj : j < steps.length), chainDone steps want.val next.val j hj) by
    unfold slh_dsa.hashes.shake.find_next_chain
    exact hgen want.val want next rfl hnext
  intro w
  induction w with
  | zero =>
    intro want next hw hnext
    refine ⟨false, want, next, ?_, fun h => Bool.noConfusion h, ?_⟩
    · unfold slh_dsa.hashes.shake.find_next_chain_loop0
      apply loop_step_done
      unfold slh_dsa.hashes.shake.find_next_chain_loop0.body
      have hgt : ¬ want > 0#u32 := by
        show ¬ want.val > (0#u32 : U32).val; rw [hw]; decide
      simp only [hgt, ↓reduceIte]
    · intro _ j hj
      unfold chainDone; rw [hw]; omega
  | succ w ih =>
    intro want next hw hnext
    have hgt : want > 0#u32 := by
      show want.val > (0#u32 : U32).val; rw [hw]; change w + 1 > 0; omega
    obtain ⟨next1, hinner, hle1, hle2, hskip, hfound⟩ := find_next_chain_inner_spec steps want next hnext
    by_cases hlt_nat : next1.val < steps.length
    · have hlt : next1 < Slice.len steps := by simpa [Slice.len] using hlt_nat
      refine ⟨true, want, next1, ?_, ?_, fun h => Bool.noConfusion h⟩
      · unfold slh_dsa.hashes.shake.find_next_chain_loop0
        apply loop_step_done
        unfold slh_dsa.hashes.shake.find_next_chain_loop0.body
        simp only [hgt, ↓reduceIte, hinner, bind_ok, hlt]
      · intro _
        have hstep_eq := hfound hlt_nat
        refine ⟨by omega, le_rfl, hlt_nat, hstep_eq, ?_, ?_, ?_⟩
        · unfold chainDone; omega
        · intro j hj
          unfold chainDone
          constructor
          · intro h
            rcases h with h0 | hgt' | ⟨heq', hjlt⟩
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr (Or.inl hgt'))
            · by_cases hjeq : j = next1.val
              · exact Or.inr hjeq
              · by_cases hjlt_nx : j < next.val
                · exact Or.inl (Or.inr (Or.inr ⟨heq', hjlt_nx⟩))
                · exact False.elim (hskip j hj (by omega) (by omega) heq')
          · intro h
            rcases h with (h0 | hgt' | ⟨heq', hjlt⟩) | hjeq
            · exact Or.inl h0
            · exact Or.inr (Or.inl hgt')
            · exact Or.inr (Or.inr ⟨heq', by omega⟩)
            · subst hjeq; exact Or.inr (Or.inr ⟨hstep_eq, by omega⟩)
        · omega
    · have hge : ¬ next1 < Slice.len steps := by simpa [Slice.len] using hlt_nat
      obtain ⟨want1, hwant1, hwant1_val⟩ := of_wp (e := want - 1#u32)
        (P := fun u => u.val = w) (by step; omega)
      have hcd_eq : ∀ j (hj : j < steps.length),
          chainDone steps want1.val 0 j hj ↔ chainDone steps want.val next.val j hj := by
        intro j hj
        unfold chainDone
        rw [hwant1_val, hw]
        constructor
        · intro h
          rcases h with h0 | hgt' | ⟨_, hlt0⟩
          · exact Or.inl h0
          · by_cases hgt2 : (steps.val[j]'hj).val > w + 1
            · exact Or.inr (Or.inl hgt2)
            · have heq : (steps.val[j]'hj).val = w + 1 := by omega
              by_cases hjlt : j < next.val
              · exact Or.inr (Or.inr ⟨heq, hjlt⟩)
              · exact False.elim (hskip j hj (by omega) (by omega) (by omega))
          · omega
        · intro h
          rcases h with h0 | hgt' | ⟨heq', _⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl (by omega))
          · exact Or.inr (Or.inl (by omega))
      obtain ⟨found, w_out, n_out, hrest, htrue, hfalse⟩ := ih want1 0#usize hwant1_val (by simp)
      refine ⟨found, w_out, n_out, ?_, ?_, ?_⟩
      · unfold slh_dsa.hashes.shake.find_next_chain_loop0
        apply loop_step_cont (a' := (want1, 0#usize))
        · unfold slh_dsa.hashes.shake.find_next_chain_loop0.body
          simp only [hgt, ↓reduceIte, hinner, bind_ok, hge, hwant1]
        · exact hrest
      · intro hf
        obtain ⟨hw_pos, hw_le, hn_lt, hstep_eq, hnot_done, hiff, hmeas⟩ := htrue hf
        have h0u : (0#usize : Usize).val = 0 := rfl
        rw [h0u] at hnot_done hiff
        refine ⟨hw_pos, by omega, hn_lt, hstep_eq, ?_, ?_, ?_⟩
        · rw [← hcd_eq n_out.val hn_lt]; exact hnot_done
        · intro j hj; rw [hiff j hj, hcd_eq j hj]
        · have h1 : want1.val * (steps.length + 1) + (steps.length - (0#usize : Usize).val) ≤
              want.val * (steps.length + 1) + (steps.length - next.val) := by
            have h0 : (0#usize : Usize).val = 0 := rfl
            rw [h0, hwant1_val, hw]
            have : (w + 1) * (steps.length + 1) = w * (steps.length + 1) + (steps.length + 1) := by ring
            omega
          omega
      · intro hf j hj
        have h0u : (0#usize : Usize).val = 0 := rfl
        rw [← hcd_eq j hj, ← h0u]
        exact hfalse hf j hj

private theorem run_loop0_spec (steps : Slice U32) :
    ∃ want : U32,
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0
        { start := 0#usize, «end» := Slice.len steps } steps 0#u32 = ok want ∧
      ∀ j (hj : j < steps.length), (steps.val[j]'hj).val ≤ want.val := by
  suffices hgen : ∀ (k : Nat) (s : Usize) (acc : U32),
      s.val ≤ steps.length → steps.length - s.val = k →
      (∀ j (hj : j < steps.length), j < s.val → (steps.val[j]'hj).val ≤ acc.val) →
      ∃ want : U32,
        slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0
          { start := s, «end» := Slice.len steps } steps acc = ok want ∧
        ∀ j (hj : j < steps.length), (steps.val[j]'hj).val ≤ want.val by
    exact hgen steps.length 0#usize 0#u32 (Nat.zero_le _) (by simp) (fun _ _ h => by change _ < 0 at h; omega)
  intro k
  induction k with
  | zero =>
    intro s acc hs hk hinv
    refine ⟨acc, ?_, fun j hj => hinv j hj (by omega)⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0
    apply loop_step_done
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0.body
    dsimp only
    rw [range_next_none (by simp [Slice.len, Slice.length] at *; omega), bind_ok_pair]
  | succ k ih =>
    intro s acc hs hk hinv
    have hlt : s.val < (Slice.len steps).val := by simp [Slice.len, Slice.length] at *; omega
    have hs_lt : s.val < steps.length := by omega
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize steps s)
      (P := fun v => v = steps.val[s.val]'hs_lt) (by step; assumption)
    set s_next : Usize := ⟨BitVec.ofNat _ (s.val + 1)⟩
    have hs_next_val : s_next.val = s.val + 1 := by
      apply usize_mk_val (s.val + 1)
      have := (Slice.len steps).hBounds
      have hlen : (Slice.len steps).val = steps.length := by simp [Slice.len]
      scalar_tac
    let acc1 : U32 := if v > acc then v else acc
    have hinv1 : ∀ j (hj : j < steps.length), j < s_next.val → (steps.val[j]'hj).val ≤ acc1.val := by
      intro j hj hjl
      by_cases hjeq : j = s.val
      · subst hjeq
        dsimp only [acc1]
        by_cases hgt : v > acc
        · simp only [hgt, ↓reduceIte]; rw [hvv]
        · simp only [hgt, ↓reduceIte]
          have : ¬ v.val > acc.val := hgt
          rw [← hvv]; omega
      · have hle := hinv j hj (by omega)
        dsimp only [acc1]
        by_cases hgt : v > acc
        · simp only [hgt, ↓reduceIte]; have : v.val > acc.val := hgt; omega
        · simp only [hgt, ↓reduceIte]; exact hle
    obtain ⟨want, hrest, hwant⟩ := ih s_next acc1 (by omega) (by omega) hinv1
    refine ⟨want, ?_, hwant⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0
    apply loop_step_cont (a' := ({ start := s_next, «end» := Slice.len steps }, acc1))
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0.body
      dsimp only
      rw [range_next_some hlt, bind_ok_pair]; dsimp only
      rw [hv, bind_ok]
      by_cases hgt : v > acc
      · simp only [hgt, ↓reduceIte, acc1, s_next]
      · simp only [hgt, ↓reduceIte, acc1, s_next]
    · exact hrest

private def BlockChainInv (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (block : Array (Array U64 1#usize) 17#usize) (idx : Nat) (cur_x : List U8) : Prop :=
  cur_x.length = 16 ∧
  (core.num.U64.to_le_bytes ((block.val[0]'(by simp)).val[0]'(by simp))).val ++
    (core.num.U64.to_le_bytes ((block.val[1]'(by simp)).val[0]'(by simp))).val = pk_seed.val ∧
  listU8ToByteArray
    ((core.num.U64.to_le_bytes ((block.val[2]'(by simp)).val[0]'(by simp))).val ++
     (core.num.U64.to_le_bytes ((block.val[3]'(by simp)).val[0]'(by simp))).val ++
     (core.num.U64.to_le_bytes ((block.val[4]'(by simp)).val[0]'(by simp))).val ++
     ((core.num.U64.to_le_bytes ((block.val[5]'(by simp)).val[0]'(by simp))).val.take 4)) =
    ByteArray.mk ((shakeAddress (vAdrs.setChainAddress idx)).data.toList.take 28).toArray ∧
  (core.num.U64.to_le_bytes ((block.val[6]'(by simp)).val[0]'(by simp))).val ++
    (core.num.U64.to_le_bytes ((block.val[7]'(by simp)).val[0]'(by simp))).val = cur_x

private theorem block_patch_hash_step (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (block : Array (Array U64 1#usize) 17#usize) (idx : Nat) (cur_x : List U8) (h : U32)
    (hinv : BlockChainInv pk_seed vAdrs block idx cur_x) :
    ∃ block1 : Array (Array U64 1#usize) 17#usize,
      (∀ {γ : Type _} (k : Array (Array U64 1#usize) 17#usize → Result γ),
        (do
          let i ← 6#usize - 1#usize
          let (a, index_mut_usize_back) ← Array.index_mut_usize block i
          let (word, ha_index_mut_usize_back) ← Aeneas.Std.Mono.ha_index_mut_usize a 0#usize
          let i1 ← lift (word &&& 4294967295#u64)
          let a1 ← lift (core.num.U32.to_be_bytes h)
          let i2 ← lift (core.num.U32.from_le_bytes a1)
          let i3 ← lift (core.convert.num.FromU64U32.from i2)
          let i4 ← i3 <<< 32#i32
          let word1 ← lift (i1 ||| i4)
          let a2 := ha_index_mut_usize_back word1
          k (index_mut_usize_back a2)) = k block1) ∧
      BlockChainInv pk_seed vAdrs block1 idx cur_x ∧
      listU8ToByteArray (blockWordsBytes block1 8 (by decide)) =
        bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress ((vAdrs.setChainAddress idx).setHashAddress h.val) ++
          listU8ToByteArray cur_x := by
  have hsub5 : (6#usize - 1#usize : Result Usize) = ok 5#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 6#usize - 1#usize) (P := fun u => u.val = 5) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  have hmut5 : Array.index_mut_usize block 5#usize =
      ok (block.val[5]'(by simp), fun x => block.set 5#usize x) := by
    unfold Array.index_mut_usize
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize block 5#usize)
      (P := fun v => v = block.val[5]'(by simp)) (by step; assumption)
    rw [hv, hvv]; simp
  set a5 := block.val[5]'(by simp)
  have hmut0 : Aeneas.Std.Mono.ha_index_mut_usize a5 0#usize =
      ok (a5.val[0]'(by simp), fun x => a5.set 0#usize x) := by
    unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize a5 0#usize)
      (P := fun v => v = a5.val[0]'(by simp)) (by step; assumption)
    rw [hv, hvv]; simp
  set w5 := a5.val[0]'(by simp)
  obtain ⟨word1, hword1_ok, hpatch⟩ := patch_hash_word_to_le_bytes w5 h
  set block1 : Array (Array U64 1#usize) 17#usize := block.set 5#usize (a5.set 0#usize word1)
  have hword5_eq : (block1.val[5]'(by simp)).val[0]'(by simp) = word1 := by
    simp [block1, Array.set_val_eq]
  have hother : ∀ k (hk : k < 17), k ≠ 5 →
      (block1.val[k]'(by simp [hk])).val[0]'(by simp) =
        (block.val[k]'(by simp [hk])).val[0]'(by simp) := by
    intro k hk hne
    simp [block1, Array.set_val_eq, List.getElem_set_ne (Ne.symm hne)]
  obtain ⟨hcur_len, hpk, hadrs, hcur⟩ := hinv
  refine ⟨block1, ?_, ?_, ?_⟩
  · intro γ k
    rw [hsub5, bind_ok, hmut5, bind_ok_pair, hmut0, bind_ok_pair]
    have hbind : (do
        let word1 ← (do
          let i1 ← lift (w5 &&& 4294967295#u64)
          let a1 ← lift (core.num.U32.to_be_bytes h)
          let i2 ← lift (core.num.U32.from_le_bytes a1)
          let i3 ← lift (core.convert.num.FromU64U32.from i2)
          let i4 ← i3 <<< 32#i32
          lift (i1 ||| i4))
        k (block.set 5#usize (a5.set 0#usize word1))) = k block1 := by
      rw [hword1_ok, bind_ok]
    simpa [bind_assoc] using hbind
  · refine ⟨hcur_len, ?_, ?_, ?_⟩
    · rw [hother 0 (by decide) (by decide), hother 1 (by decide) (by decide)]; exact hpk
    · rw [hother 2 (by decide) (by decide), hother 3 (by decide) (by decide),
          hother 4 (by decide) (by decide), hword5_eq, hpatch]
      have hlen4 : ((core.num.U64.to_le_bytes w5).val.take 4).length = 4 := by simp
      rw [List.take_left' hlen4]
      exact hadrs
    · rw [hother 6 (by decide) (by decide), hother 7 (by decide) (by decide)]; exact hcur
  · have hbw : blockWordsBytes block1 8 (by decide) =
        ((core.num.U64.to_le_bytes ((block1.val[0]'(by simp)).val[0]'(by simp))).val ++
         (core.num.U64.to_le_bytes ((block1.val[1]'(by simp)).val[0]'(by simp))).val) ++
        (((core.num.U64.to_le_bytes ((block1.val[2]'(by simp)).val[0]'(by simp))).val ++
          (core.num.U64.to_le_bytes ((block1.val[3]'(by simp)).val[0]'(by simp))).val ++
          (core.num.U64.to_le_bytes ((block1.val[4]'(by simp)).val[0]'(by simp))).val ++
          ((core.num.U64.to_le_bytes w5).val.take 4)) ++
         u32ToBeBytes h) ++
        ((core.num.U64.to_le_bytes ((block1.val[6]'(by simp)).val[0]'(by simp))).val ++
         (core.num.U64.to_le_bytes ((block1.val[7]'(by simp)).val[0]'(by simp))).val) := by
      simp only [blockWordsBytes, List.range_succ, List.range_zero, List.flatMap_append,
        List.flatMap_cons, List.flatMap_nil, List.nil_append, List.append_nil, List.append_assoc,
        show (0 : Nat) < 17 by decide, show (1 : Nat) < 17 by decide,
        show (2 : Nat) < 17 by decide, show (3 : Nat) < 17 by decide,
        show (4 : Nat) < 17 by decide, show (5 : Nat) < 17 by decide,
        show (6 : Nat) < 17 by decide, show (7 : Nat) < 17 by decide, ↓reduceDIte]
      rw [hword5_eq, hpatch]
      simp only [List.append_assoc]
    rw [hbw, hother 0 (by decide) (by decide), hother 1 (by decide) (by decide),
        hother 2 (by decide) (by decide), hother 3 (by decide) (by decide),
        hother 4 (by decide) (by decide), hother 6 (by decide) (by decide),
        hother 7 (by decide) (by decide), hpk, hcur]
    have hmap_app : ∀ xs ys : List U8,
        listU8ToByteArray (xs ++ ys) = listU8ToByteArray xs ++ listU8ToByteArray ys := by
      intro xs ys; unfold listU8ToByteArray
      apply ByteArray.ext; simp [ByteArray.data_append, List.map_append]
    rw [hmap_app, hmap_app, hmap_app, hadrs]
    rw [← bytesToByteArray_arrayToBytes pk_seed]
    have hadrs_full :
        ByteArray.mk ((shakeAddress (vAdrs.setChainAddress idx)).data.toList.take 28).toArray ++
          listU8ToByteArray (u32ToBeBytes h) =
        shakeAddress ((vAdrs.setChainAddress idx).setHashAddress h.val) := by
      have hh_lt : h.val < 2 ^ 32 := h.hBounds
      rw [adrs_setChain_setHash_bytes vAdrs idx h.val hh_lt]
      have hmk : (⟨BitVec.ofNat 32 h.val⟩ : U32) = h :=
        UScalar.eq_of_val_eq (u32_mk_val h.val hh_lt)
      rw [hmk]
      unfold listU8ToByteArray
      apply ByteArray.ext
      simp [ByteArray.data_append]
    rw [hadrs_full]

private theorem run_loop1_loop1_spec (block : Array (Array U64 1#usize) 17#usize)
    (digest : Array (Array U64 1#usize) 4#usize) :
    ∃ block1 : Array (Array U64 1#usize) 17#usize,
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1
        { start := 0#usize, «end» := 2#usize } 6#usize block digest = ok block1 ∧
      (∀ k (hk : k < 6),
        (block1.val[k]'(by simp; omega)).val[0]'(by simp) =
          (block.val[k]'(by simp; omega)).val[0]'(by simp)) ∧
      (block1.val[6]'(by simp)).val[0]'(by simp) = (digest.val[0]'(by simp)).val[0]'(by simp) ∧
      (block1.val[7]'(by simp)).val[0]'(by simp) = (digest.val[1]'(by simp)).val[0]'(by simp) := by
  let b1 : Array (Array U64 1#usize) 17#usize := block.set 6#usize (digest.val[0]'(by simp))
  let b2 : Array (Array U64 1#usize) 17#usize := b1.set 7#usize (digest.val[1]'(by simp))
  have hstep : ∀ (k : Usize) (hk : k.val < 2) (cur : Array (Array U64 1#usize) 17#usize),
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1.body
        6#usize digest { start := k, «end» := 2#usize } cur =
        ok (cont ({ start := ⟨BitVec.ofNat _ (k.val + 1)⟩, «end» := 2#usize },
          cur.set ⟨BitVec.ofNat _ (6 + k.val)⟩ (digest.val[k.val]'(by simp; omega)))) := by
    intro k hk cur
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1.body
    rw [range_next_some hk, bind_ok_pair]; dsimp only
    obtain ⟨a, ha, hav⟩ := of_wp (e := Array.index_usize digest k)
      (P := fun v => v = digest.val[k.val]'(by simp; omega)) (by step; assumption)
    have hcl : Aeneas.Std.Mono.ha_clone a = ok a := by
      cases a with
      | mk l =>
        cases l with
        | cons x t =>
          cases t with
          | nil =>
            unfold Aeneas.Std.Mono.ha_clone
            change (do
              let r ← Aeneas.Std.Mono.cloneListLen (fun v : U64 => ok v) [x]
              ok (Array.from (n := 1#usize) r.val (by simpa using r.property))) = _
            have hcl1 : Aeneas.Std.Mono.cloneListLen (fun v : U64 => ok v) [x] = ok ⟨[x], rfl⟩ := by
              simp [Aeneas.Std.Mono.cloneListLen]
            rw [hcl1, bind_tc_ok]
            rfl
    obtain ⟨idx, hidx, hidxv⟩ := of_wp (e := 6#usize + k)
      (P := fun u => u.val = 6 + k.val) (by step; omega)
    have hidx_eq : idx = ⟨BitVec.ofNat _ (6 + k.val)⟩ :=
      UScalar.eq_of_val_eq (by rw [hidxv, usize_mk_val (6 + k.val) (by scalar_tac)])
    have hmut : Array.index_mut_usize cur idx =
        ok (cur.val[idx.val]'(by simp; omega), fun x => cur.set idx x) := by
      unfold Array.index_mut_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize cur idx)
        (P := fun v => v = cur.val[idx.val]'(by simp; omega)) (by step; assumption)
      rw [hv, hvv]; simp
    rw [ha, bind_ok, hcl, bind_ok, hidx, bind_ok, hmut, bind_ok_pair, hav, hidx_eq]
  refine ⟨b2, ?_, ?_, ?_, ?_⟩
  · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, b1))
    · have hs := hstep 0#usize (by decide) block
      have h1 : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
        UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
      have h6 : (⟨BitVec.ofNat _ (6 + (0#usize : Usize).val)⟩ : Usize) = 6#usize :=
        UScalar.eq_of_val_eq (by rw [usize_mk_val (6 + (0#usize : Usize).val) (by scalar_tac)]; rfl)
      rw [h1, h6] at hs; exact hs
    · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, b2))
      · have hs := hstep 1#usize (by decide) b1
        have h2 : (⟨BitVec.ofNat _ ((1#usize : Usize).val + 1)⟩ : Usize) = 2#usize :=
          UScalar.eq_of_val_eq (by rw [usize_mk_val ((1#usize : Usize).val + 1) (by scalar_tac)]; rfl)
        have h7 : (⟨BitVec.ofNat _ (6 + (1#usize : Usize).val)⟩ : Usize) = 7#usize :=
          UScalar.eq_of_val_eq (by rw [usize_mk_val (6 + (1#usize : Usize).val) (by scalar_tac)]; rfl)
        rw [h2, h7] at hs; exact hs
      · apply loop_step_done
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1.body
        dsimp only
        rw [range_next_none (by decide), bind_ok_pair]
  · intro k hk
    simp [b2, b1, Array.set_val_eq, List.getElem_set_ne (by omega : 7 ≠ k),
          List.getElem_set_ne (by omega : 6 ≠ k)]
  · simp [b2, b1, Array.set_val_eq]
  · simp [b2, b1, Array.set_val_eq]

private theorem run_loop1_loop2_loop0_spec (digest : Array (Array U64 1#usize) 4#usize) :
    ∃ v : Array U64 2#usize,
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2_loop0
        { start := 0#usize, «end» := 2#usize } digest 0#usize (Array.repeat 2#usize 0#u64) = ok v ∧
      v.val[0]'(by simp) = (digest.val[0]'(by simp)).val[0]'(by simp) ∧
      v.val[1]'(by simp) = (digest.val[1]'(by simp)).val[0]'(by simp) := by
  let v0 := Array.repeat 2#usize 0#u64
  let v1 := v0.set 0#usize ((digest.val[0]'(by simp)).val[0]'(by simp))
  let v2 := v1.set 1#usize ((digest.val[1]'(by simp)).val[0]'(by simp))
  have hstep : ∀ (k : Usize) (hk : k.val < 2) (cur : Array U64 2#usize),
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2_loop0.body
        digest 0#usize { start := k, «end» := 2#usize } cur =
        ok (cont ({ start := ⟨BitVec.ofNat _ (k.val + 1)⟩, «end» := 2#usize },
          cur.set k ((digest.val[k.val]'(by simp; omega)).val[0]'(by simp)))) := by
    intro k hk cur
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2_loop0.body
    rw [range_next_some hk, bind_ok_pair]; dsimp only
    obtain ⟨a, ha, hav⟩ := of_wp (e := Array.index_usize digest k)
      (P := fun v => v = digest.val[k.val]'(by simp; omega)) (by step; assumption)
    have hha : Aeneas.Std.Mono.ha_index_usize a 0#usize = ok (a.val[0]'(by simp)) := by
      unfold Aeneas.Std.Mono.ha_index_usize
      obtain ⟨w, hw, hwv⟩ := of_wp (e := Array.index_usize a 0#usize)
        (P := fun v => v = a.val[0]'(by simp)) (by step; assumption)
      rw [hw, hwv]
    have hmut : Array.index_mut_usize cur k =
        ok (cur.val[k.val]'(by simp; omega), fun x => cur.set k x) := by
      unfold Array.index_mut_usize
      obtain ⟨w, hw, hwv⟩ := of_wp (e := Array.index_usize cur k)
        (P := fun v => v = cur.val[k.val]'(by simp; omega)) (by step; assumption)
      rw [hw, hwv]; simp
    rw [ha, bind_ok, hha, bind_ok, hmut, bind_ok_pair, hav]
  refine ⟨v2, ?_, by simp [v2, v1, Array.set_val_eq], by simp [v2, v1, Array.set_val_eq]⟩
  unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2_loop0
  apply loop_step_cont (a' := ({ start := 1#usize, «end» := 2#usize }, v1))
  · have hs := hstep 0#usize (by decide) v0
    have h1 : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
      UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
    rw [h1] at hs; exact hs
  · apply loop_step_cont (a' := ({ start := 2#usize, «end» := 2#usize }, v2))
    · have hs := hstep 1#usize (by decide) v1
      have h2 : (⟨BitVec.ofNat _ ((1#usize : Usize).val + 1)⟩ : Usize) = 2#usize :=
        UScalar.eq_of_val_eq (by rw [usize_mk_val ((1#usize : Usize).val + 1) (by scalar_tac)]; rfl)
      rw [h2] at hs; exact hs
    · apply loop_step_done
      unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2_loop0.body
      dsimp only
      rw [range_next_none (by decide), bind_ok_pair]

private theorem run_loop1_loop2_spec (vals : Slice (Array U8 16#usize))
    (digest : Array (Array U64 1#usize) 4#usize) (lane : slh_dsa.hashes.shake.Lane)
    (hchain : lane.chain.val < vals.length)
    (hhash_lt : lane.hash.val + 1 < 2 ^ 32) (hleft_pos : 0 < lane.left.val) :
    ∃ (vals1 : Slice (Array U8 16#usize))
      (lanes1 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize),
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2
        { start := 0#usize, «end» := 2#usize } { start := 0#usize, «end» := 1#usize }
        vals digest (Array.make 1#usize [some lane]) = ok (vals1, lanes1) ∧
      ∃ hlen1 : vals1.val.length = vals.val.length,
      (lane.left.val = 1 →
        lanes1 = Array.make 1#usize [none] ∧
        (vals1.val[lane.chain.val]'(by rw [hlen1]; exact hchain)).val =
          (core.num.U64.to_le_bytes ((digest.val[0]'(by simp)).val[0]'(by simp))).val ++
            (core.num.U64.to_le_bytes ((digest.val[1]'(by simp)).val[0]'(by simp))).val ∧
        (∀ j (hj : j < vals.length), j ≠ lane.chain.val →
          vals1.val[j]'(by rw [hlen1]; exact hj) = vals.val[j]'hj)) ∧
      (lane.left.val > 1 →
        vals1 = vals ∧
        lanes1 = Array.make 1#usize [some {
          chain := lane.chain,
          hash := ⟨BitVec.ofNat 32 (lane.hash.val + 1)⟩,
          left := ⟨BitVec.ofNat 32 (lane.left.val - 1)⟩
        }]) := by
  set lanes0 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize := Array.make 1#usize [some lane]
  have hmut_l0 : Aeneas.Std.Mono.ha_index_mut_usize lanes0 0#usize =
      ok (some lane, fun x => lanes0.set 0#usize x) := by
    unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes0 0#usize)
      (P := fun v => v = lanes0.val[0]'(by simp)) (by step; assumption)
    rw [hv, hvv]; simp [lanes0]
  obtain ⟨hi_u, hhi, hhi_val⟩ := of_wp (e := lane.hash + 1#u32)
    (P := fun u => u.val = lane.hash.val + 1) (by step; omega)
  obtain ⟨hl_u, hhl, hhl_val⟩ := of_wp (e := lane.left - 1#u32)
    (P := fun u => u.val = lane.left.val - 1) (by step; omega)
  have h1_eq : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
    UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
  by_cases hlast : lane.left.val = 1
  · have hl_zero : hl_u = 0#u32 := UScalar.eq_of_val_eq (by rw [hhl_val]; change lane.left.val - 1 = 0; omega)
    obtain ⟨val_arr, hval_arr, hv0, hv1⟩ := run_loop1_loop2_loop0_spec digest
    have hmut_v : Slice.index_mut_usize vals lane.chain =
        ok (vals.val[lane.chain.val]'hchain, fun x => vals.set lane.chain x) := by
      unfold Slice.index_mut_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Slice.index_usize vals lane.chain)
        (P := fun v => v = vals.val[lane.chain.val]'hchain) (by step; assumption)
      rw [hv, hvv]; simp
    set a_cur := vals.val[lane.chain.val]'hchain
    obtain ⟨s3, hs3, hs3_val⟩ := store_2_spec (Array.to_slice val_arr) (Array.to_slice a_cur)
      (by simp) (by simp)
    have hs3_len : s3.val.length = 16 := by rw [hs3_val]; simp
    set lanes1 := lanes0.set 0#usize (some { lane with hash := hi_u, left := hl_u })
    have hmut_l1 : Aeneas.Std.Mono.ha_index_mut_usize lanes1 0#usize =
        ok (lanes1.val[0]'(by simp), fun x => lanes1.set 0#usize x) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes1 0#usize)
        (P := fun v => v = lanes1.val[0]'(by simp)) (by step; assumption)
      rw [hv, hvv]; simp
    set lanes2 := lanes1.set 0#usize none
    have hlanes2 : lanes2 = Array.make 1#usize [none] := by
      rw [Aeneas.Std.Array.eq_iff]; simp [lanes2, lanes1, lanes0, Array.set_val_eq]
    set vals1 := vals.set lane.chain (a_cur.from_slice s3)
    refine ⟨vals1, lanes2, ?_, by simp [vals1], ?_, fun h => by omega⟩
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2
      apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, vals1, lanes2))
      · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2.body
        dsimp only
        rw [range_next_some (by decide), bind_ok_pair]; dsimp only
        rw [h1_eq, hmut_l0, bind_ok_pair]; dsimp only
        rw [hhi, bind_ok, hhl, bind_ok]
        simp only [hl_zero, ↓reduceIte, hval_arr, bind_ok]
        unfold lift Aeneas.Std.Mono.ha_as_mut_slice
        rw [bind_ok, hmut_v, bind_ok_pair, bind_ok]
        dsimp only [Array.to_slice_mut]
        change (do
          let s3' ← slh_dsa.hashes.shake.store val_arr.to_slice a_cur.to_slice
          let (_, ha_index_mut_usize_back1) ←
            Aeneas.Std.Mono.ha_index_mut_usize
              (lanes0.set 0#usize (some { chain := lane.chain, hash := hi_u, left := 0#u32 })) 0#usize
          ok (cont (({ start := 1#usize, «end» := 1#usize } : core.ops.range.Range Usize),
            vals.set lane.chain (a_cur.from_slice s3'), ha_index_mut_usize_back1 none))) = _
        rw [hs3, bind_tc_ok, ← hl_zero]
        change (do
          let (_, ha_index_mut_usize_back1) ← Aeneas.Std.Mono.ha_index_mut_usize lanes1 0#usize
          ok (cont (({ start := 1#usize, «end» := 1#usize } : core.ops.range.Range Usize),
            vals.set lane.chain (a_cur.from_slice s3), ha_index_mut_usize_back1 none))) = _
        rw [hmut_l1, bind_tc_ok]
      · apply loop_step_done
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2.body
        dsimp only
        rw [range_next_none (by decide), bind_ok_pair]
    · intro _
      refine ⟨hlanes2, ?_, ?_⟩
      · have hv_get : vals1.val[lane.chain.val]'(by simp [vals1, hchain]) = a_cur.from_slice s3 := by
          simp [vals1, Slice.set_val_eq]
        rw [hv_get]
        have hfs : (a_cur.from_slice s3).val = s3.val := by
          simp [Array.from_slice, hs3_len]
        rw [hfs, hs3_val]
        simp [hv0, hv1]
      · intro j hj hne
        simp [vals1, Slice.set_val_eq, List.getElem_set_ne (Ne.symm hne)]
  · have hl_ne : ¬ hl_u = 0#u32 := by
      intro h; have := congrArg UScalar.val h; rw [hhl_val] at this; change lane.left.val - 1 = 0 at this; omega
    have hhi_eq : hi_u = ⟨BitVec.ofNat 32 (lane.hash.val + 1)⟩ :=
      UScalar.eq_of_val_eq (by rw [hhi_val, u32_mk_val (lane.hash.val + 1) hhash_lt])
    have hhl_eq : hl_u = ⟨BitVec.ofNat 32 (lane.left.val - 1)⟩ :=
      UScalar.eq_of_val_eq (by rw [hhl_val, u32_mk_val (lane.left.val - 1) (by scalar_tac)])
    set lanes1 := lanes0.set 0#usize (some { lane with hash := hi_u, left := hl_u })
    have hlanes1 : lanes1 = Array.make 1#usize [some {
        chain := lane.chain,
        hash := ⟨BitVec.ofNat 32 (lane.hash.val + 1)⟩,
        left := ⟨BitVec.ofNat 32 (lane.left.val - 1)⟩
      }] := by
      rw [Aeneas.Std.Array.eq_iff]; simp [lanes1, lanes0, Array.set_val_eq, hhi_eq, hhl_eq]
    refine ⟨vals, lanes1, ?_, rfl, fun h => by omega, fun _ => ⟨rfl, hlanes1⟩⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2
    apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, vals, lanes1))
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2.body
      dsimp only
      rw [range_next_some (by decide), bind_ok_pair]; dsimp only
      rw [h1_eq, hmut_l0, bind_ok_pair]; dsimp only
      rw [hhi, bind_ok, hhl, bind_ok]
      simp only [hl_ne, ↓reduceIte]; rfl
    · apply loop_step_done
      unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2.body
      dsimp only
      rw [range_next_none (by decide), bind_ok_pair]

private theorem run_loop1_loop0_active_spec
    (wh : slh_dsa.address.WotsHash)
    (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure)
    (vals : Slice (Array U8 16#usize)) (start steps : Slice U32)
    (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (block : Array (Array U64 1#usize) 17#usize) (lane : slh_dsa.hashes.shake.Lane)
    (want : U32) (next : Usize) (cur_x : List U8)
    (hinv : BlockChainInv pk_seed vAdrs block lane.chain.val cur_x) :
    ∃ block1 : Array (Array U64 1#usize) 17#usize,
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
        { start := 0#usize, «end» := 1#usize } wh c vals start steps 6#usize block
        (Array.make 1#usize [some lane]) want next false =
        ok (block1, Array.make 1#usize [some lane], want, next, true) ∧
      BlockChainInv pk_seed vAdrs block1 lane.chain.val cur_x ∧
      listU8ToByteArray (blockWordsBytes block1 8 (by decide)) =
        bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val) ++
          listU8ToByteArray cur_x := by
  obtain ⟨block1, hpatch, hinv1, hbw1⟩ :=
    block_patch_hash_step pk_seed vAdrs block lane.chain.val cur_x lane.hash hinv
  have h1_eq : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
    UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
  set lanes0 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize := Array.make 1#usize [some lane]
  have hidx0 : Aeneas.Std.Mono.ha_index_usize lanes0 0#usize = ok (some lane) := by
    unfold Aeneas.Std.Mono.ha_index_usize
    obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes0 0#usize)
      (P := fun v => v = lanes0.val[0]'(by simp)) (by step; assumption)
    rw [hv, hvv]; rfl
  refine ⟨block1, ?_, hinv1, hbw1⟩
  unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
  apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, block1, lanes0, want, next, true))
  · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
    dsimp only
    rw [range_next_some (by decide), bind_ok_pair]; dsimp only
    rw [h1_eq, hidx0, bind_ok]
    have hnone : core.option.Option.is_none (some lane) = false := rfl
    simp only [hnone, Bool.false_eq_true, ↓reduceIte]
    exact hpatch (fun b => ok (cont (({ start := 1#usize, «end» := 1#usize } : core.ops.range.Range Usize), b, lanes0, want, next, true)))
  · apply loop_step_done
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
    dsimp only
    rw [range_next_none (by decide), bind_ok_pair]

private theorem run_one_hash_step
    (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (vals : Slice (Array U8 16#usize))
    (block1 : Array (Array U64 1#usize) 17#usize)
    (digest : Array (Array U64 1#usize) 4#usize)
    (lane : slh_dsa.hashes.shake.Lane)
    (cur_x : List U8)
    (hchain : lane.chain.val < vals.length)
    (hhash_lt : lane.hash.val + 1 < 2 ^ 32)
    (hleft_pos : 0 < lane.left.val)
    (hinv : BlockChainInv pk_seed vAdrs block1 lane.chain.val cur_x)
    (hbw : listU8ToByteArray (blockWordsBytes block1 8 (by decide)) =
      bytesToByteArray (arrayToBytes pk_seed) ++ shakeAddress ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val) ++
        listU8ToByteArray cur_x) :
    ∃ (vals1 : Slice (Array U8 16#usize))
      (block2 : Array (Array U64 1#usize) 17#usize)
      (digest1 : Array (Array U64 1#usize) 4#usize)
      (lanes2 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize)
      (next_x : List U8),
      (∀ {γ : Type _} (k : Slice (Array U8 16#usize) → Array (Array U64 1#usize) 17#usize → Array (Array U64 1#usize) 4#usize → Array (Option slh_dsa.hashes.shake.Lane) 1#usize → Result γ),
        (do
          let i ← 6#usize + 2#usize
          let (s3, to_slice_mut_back) ← lift (Array.to_slice_mut digest)
          let s4 ← slh_dsa.hashes.shake.run_first_block block1 i s3
          let iter1 ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 2#usize }
          let digest1 := to_slice_mut_back s4
          let block2 ←
            slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1
              iter1 6#usize block1 digest1
          let iter2 ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 1#usize }
          let (s5, lanes2) ←
            slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2
              iter1 iter2 vals digest1 (Array.make 1#usize [some lane])
          k s5 block2 digest1 lanes2) = k vals1 block2 digest1 lanes2) ∧
      ∃ hlen1 : vals1.val.length = vals.val.length,
      ∃ hnext_len : next_x.length = 16,
      listU8ToBytes16 next_x hnext_len =
        shake128sPrims.F (arrayToBytes pk_seed)
          ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val)
          (listU8ToBytes16 cur_x hinv.1) ∧
      BlockChainInv pk_seed vAdrs block2 lane.chain.val next_x ∧
      (lane.left.val = 1 →
        lanes2 = Array.make 1#usize [none] ∧
        (vals1.val[lane.chain.val]'(by rw [hlen1]; exact hchain)).val = next_x ∧
        (∀ j (hj : j < vals.length), j ≠ lane.chain.val →
          vals1.val[j]'(by rw [hlen1]; exact hj) = vals.val[j]'hj)) ∧
      (lane.left.val > 1 →
        vals1 = vals ∧
        lanes2 = Array.make 1#usize [some {
          chain := lane.chain,
          hash := ⟨BitVec.ofNat 32 (lane.hash.val + 1)⟩,
          left := ⟨BitVec.ofNat 32 (lane.left.val - 1)⟩
        }]) := by
  have hadd8 : (6#usize + 2#usize : Result Usize) = ok 8#usize := by
    obtain ⟨u, hu, huv⟩ := of_wp (e := 6#usize + 2#usize) (P := fun u => u.val = 8) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  obtain ⟨s4, hs4_len, hs4, hs4_bytes⟩ := run_first_block_8_spec block1 (Array.to_slice digest) (by simp)
  set digest1 := digest.from_slice s4
  have hd1_val : digest1.val = s4.val := by simp [digest1, Array.from_slice, hs4_len]
  have hd1_0 : (digest1.val[0]'(by simp)).val[0]'(by simp) = (s4.val[0]'(by omega)).val[0]'(by simp) := by
    simp [hd1_val]
  have hd1_1 : (digest1.val[1]'(by simp)).val[0]'(by simp) = (s4.val[1]'(by omega)).val[0]'(by simp) := by
    simp [hd1_val]
  obtain ⟨block2, hloop1, hb2_lo, hb2_6, hb2_7⟩ := run_loop1_loop1_spec block1 digest1
  obtain ⟨vals1, lanes2, hloop2, hvals1_len, hlast, hmore⟩ :=
    run_loop1_loop2_spec vals digest1 lane hchain hhash_lt hleft_pos
  set next_x : List U8 :=
    (core.num.U64.to_le_bytes ((digest1.val[0]'(by simp)).val[0]'(by simp))).val ++
      (core.num.U64.to_le_bytes ((digest1.val[1]'(by simp)).val[0]'(by simp))).val
  have hnext_len : next_x.length = 16 := by simp [next_x]
  have hnext_eq : listU8ToBytes16 next_x hnext_len =
      shake128sPrims.F (arrayToBytes pk_seed)
        ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val)
        (listU8ToBytes16 cur_x hinv.1) := by
    apply bytes16_eq_of_ba
    rw [bytesToByteArray_listU8ToBytes16]
    change listU8ToByteArray next_x =
      bytesToByteArray (shakeF (arrayToBytes pk_seed)
        ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val)
        (listU8ToBytes16 cur_x hinv.1))
    unfold shakeF bytesToByteArray
    simp only [next_x, hd1_0, hd1_1]
    rw [hs4_bytes, hbw]
    have hcur_ba : ByteArray.mk (listU8ToBytes16 cur_x hinv.1).toArray = listU8ToByteArray cur_x :=
      bytesToByteArray_listU8ToBytes16 cur_x hinv.1
    have hpk_ba : ByteArray.mk (arrayToBytes pk_seed).toArray = bytesToByteArray (arrayToBytes pk_seed) := rfl
    rw [hcur_ba, hpk_ba]
    simp only [ByteArray.append_assoc]
    have hsz : (VCVio.Algorithms.Keccak.shake256
      (bytesToByteArray (arrayToBytes pk_seed) ++
        (shakeAddress ((vAdrs.setChainAddress lane.chain.val).setHashAddress lane.hash.val) ++
          listU8ToByteArray cur_x)) 16).size = 16 := by
      simp [VCVio.Algorithms.Keccak.shake256]
    exact (byteArrayPrefixOrZero_eq _ hsz).symm
  obtain ⟨_, hpk, hadrs, _⟩ := hinv
  have hinv2 : BlockChainInv pk_seed vAdrs block2 lane.chain.val next_x := by
    refine ⟨hnext_len, ?_, ?_, ?_⟩
    · rw [hb2_lo 0 (by decide), hb2_lo 1 (by decide)]; exact hpk
    · rw [hb2_lo 2 (by decide), hb2_lo 3 (by decide), hb2_lo 4 (by decide), hb2_lo 5 (by decide)]; exact hadrs
    · rw [hb2_6, hb2_7]
  refine ⟨vals1, block2, digest1, lanes2, next_x, ?_, hvals1_len, hnext_len, hnext_eq, hinv2, hlast, hmore⟩
  intro γ k
  rw [hadd8, bind_ok]
  unfold lift Aeneas.Std.Mono.range_into_iter
  rw [bind_ok_pair]
  change (do
    let s4' ← slh_dsa.hashes.shake.run_first_block block1 8#usize (Array.to_slice digest)
    let iter1 ← ok { start := 0#usize, «end» := 2#usize }
    let digest1' := digest.from_slice s4'
    let block2' ←
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop1
        iter1 6#usize block1 digest1'
    let iter2 ← ok { start := 0#usize, «end» := 1#usize }
    let (s5, lanes2') ←
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop2
        iter1 iter2 vals digest1' (Array.make 1#usize [some lane])
    k s5 block2' digest1' lanes2') = k vals1 block2 digest1 lanes2
  rw [hs4, bind_ok, bind_ok]; dsimp only
  rw [hloop1, bind_ok, bind_ok, hloop2, bind_ok_pair]

private theorem run_loop1_active_reduce
    (wh : slh_dsa.address.WotsHash)
    (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure)
    (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (start steps : Slice U32) (want : U32) (next : Usize)
    (rem : Nat) :
    ∀ (vals : Slice (Array U8 16#usize))
      (block : Array (Array U64 1#usize) 17#usize)
      (digest : Array (Array U64 1#usize) 4#usize)
      (chain_idx : Usize) (h : U32) (cur_x : List U8)
      (hchain : chain_idx.val < vals.length)
      (_hhash_bound : h.val + (rem + 1) < 2 ^ 32)
      (hinv : BlockChainInv pk_seed vAdrs block chain_idx.val cur_x),
    ∃ (vals_fin : Slice (Array U8 16#usize))
      (block_fin : Array (Array U64 1#usize) 17#usize)
      (digest_fin : Array (Array U64 1#usize) 4#usize),
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
        6#usize wh c vals start steps 6#usize 1#usize block digest
        (Array.make 1#usize [some { chain := chain_idx, hash := h, left := ⟨BitVec.ofNat 32 (rem + 1)⟩ }])
        want next =
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
        6#usize wh c vals_fin start steps 6#usize 1#usize block_fin digest_fin
        (Array.make 1#usize [none]) want next ∧
      ∃ hlen_fin : vals_fin.val.length = vals.val.length,
      (core.num.U64.to_le_bytes ((block_fin.val[0]'(by simp)).val[0]'(by simp))).val ++
        (core.num.U64.to_le_bytes ((block_fin.val[1]'(by simp)).val[0]'(by simp))).val = pk_seed.val ∧
      arrayToBytes (vals_fin.val[chain_idx.val]'(by rw [hlen_fin]; exact hchain)) =
        SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress chain_idx.val)
          (listU8ToBytes16 cur_x hinv.1) h.val (rem + 1) ∧
      (∀ j (hj : j < vals.length), j ≠ chain_idx.val →
        vals_fin.val[j]'(by rw [hlen_fin]; exact hj) = vals.val[j]'hj) := by
  induction rem with
  | zero =>
    intro vals block digest chain_idx h cur_x hchain hhash_bound hinv
    set lane : slh_dsa.hashes.shake.Lane := { chain := chain_idx, hash := h, left := ⟨BitVec.ofNat 32 1⟩ }
    have hleft1 : lane.left.val = 1 := u32_mk_val 1 (by decide)
    obtain ⟨block1, hloop0, hinv1, hbw1⟩ :=
      run_loop1_loop0_active_spec wh c vals start steps pk_seed vAdrs block lane want next cur_x hinv
    obtain ⟨vals1, block2, digest1, lanes2, next_x, hstep, hvals1_len, _, hnext_eq, hinv2, hlast, _⟩ :=
      run_one_hash_step pk_seed vAdrs vals block1 digest lane cur_x hchain (by omega) (by omega) hinv1 hbw1
    obtain ⟨hlanes2, hval_idx, hval_other⟩ := hlast hleft1
    refine ⟨vals1, block2, digest1, ?_, hvals1_len, hinv2.2.1, ?_, hval_other⟩
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
      apply loop_step_cont (a' := (vals1, block2, digest1, Array.make 1#usize [none], want, next))
      · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
        dsimp only
        unfold Aeneas.Std.Mono.range_into_iter
        rw [bind_ok, hloop0, bind_ok_5]
        simp only [↓reduceIte]
        have hstep' := hstep (fun s5 b2 d1 l2 => ok (cont (s5, b2, d1, l2, want, next) : ControlFlow _ (Slice (Array U8 16#usize))))
        rw [hlanes2] at hstep'
        simpa [Aeneas.Std.Mono.range_into_iter, bind_ok] using hstep'
      · rfl
    · dsimp only [lane] at hval_idx hnext_eq
      apply bytes16_eq_of_ba
      rw [bytesToByteArray_arrayToBytes, hval_idx, ← bytesToByteArray_listU8ToBytes16 next_x hinv2.1, hnext_eq]
      erw [chain_step_front, SLHDSA.chain_zero]
  | succ rem ih =>
    intro vals block digest chain_idx h cur_x hchain hhash_bound hinv
    set lane : slh_dsa.hashes.shake.Lane := { chain := chain_idx, hash := h, left := ⟨BitVec.ofNat 32 (rem + 2)⟩ }
    have hleft_val : lane.left.val = rem + 2 := u32_mk_val (rem + 2) (by omega)
    obtain ⟨block1, hloop0, hinv1, hbw1⟩ :=
      run_loop1_loop0_active_spec wh c vals start steps pk_seed vAdrs block lane want next cur_x hinv
    obtain ⟨vals1, block2, digest1, lanes2, next_x, hstep, _, _, hnext_eq, hinv2, _, hmore⟩ :=
      run_one_hash_step pk_seed vAdrs vals block1 digest lane cur_x hchain
        (by change h.val + 1 < 2 ^ 32; omega) (by omega) hinv1 hbw1
    obtain ⟨hvals1_eq, hlanes2⟩ := hmore (by omega)
    set h1 : U32 := ⟨BitVec.ofNat 32 (h.val + 1)⟩
    have hh1_val : h1.val = h.val + 1 := u32_mk_val (h.val + 1) (by omega)
    have hlanes2' : lanes2 = Array.make 1#usize [some {
        chain := chain_idx, hash := h1, left := ⟨BitVec.ofNat 32 (rem + 1)⟩ }] := by
      rw [hlanes2]
      have hsub : lane.left.val - 1 = rem + 1 := by omega
      simp only [lane, h1, hsub]
    obtain ⟨vals_fin, block_fin, digest_fin, hrest, hlen_fin, hpk_fin, hval_fin, hother_fin⟩ :=
      ih vals block2 digest1 chain_idx h1 next_x hchain (by omega) hinv2
    refine ⟨vals_fin, block_fin, digest_fin, ?_, hlen_fin, hpk_fin, ?_, hother_fin⟩
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
      apply loop_step_cont (a' := (vals, block2, digest1,
        Array.make 1#usize [some { chain := chain_idx, hash := h1, left := ⟨BitVec.ofNat 32 (rem + 1)⟩ }],
        want, next))
      · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
        dsimp only
        unfold Aeneas.Std.Mono.range_into_iter
        rw [bind_ok, hloop0, bind_ok_5]
        simp only [↓reduceIte]
        have hstep' := hstep (fun s5 b2 d1 l2 => ok (cont (s5, b2, d1, l2, want, next) : ControlFlow _ (Slice (Array U8 16#usize))))
        rw [hvals1_eq, hlanes2'] at hstep'
        simpa [Aeneas.Std.Mono.range_into_iter, bind_ok] using hstep'
      · exact hrest
    · dsimp only [lane] at hnext_eq
      rw [hval_fin, hnext_eq, hh1_val]
      erw [← chain_step_front]

private theorem run_loop1_loop0_loop0_spec (block : Array (Array U64 1#usize) 17#usize)
    (words : Array U64 8#usize) :
    ∃ block1 : Array (Array U64 1#usize) 17#usize,
      slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0
        { start := 0#usize, «end» := 6#usize } block 0#usize words = ok block1 ∧
      (block1.val[0]'(by simp)).val[0]'(by simp) = (block.val[0]'(by simp)).val[0]'(by simp) ∧
      (block1.val[1]'(by simp)).val[0]'(by simp) = (block.val[1]'(by simp)).val[0]'(by simp) ∧
      (∀ k (hk : k < 6),
        (block1.val[2 + k]'(by simp; omega)).val[0]'(by simp) = words.val[k]'(by simp; omega)) := by
  suffices hgen : ∀ (rem : Nat) (s : Usize) (cur : Array (Array U64 1#usize) 17#usize)
      (hs : s.val ≤ 6), 6 - s.val = rem →
      (cur.val[0]'(by simp)).val[0]'(by simp) = (block.val[0]'(by simp)).val[0]'(by simp) →
      (cur.val[1]'(by simp)).val[0]'(by simp) = (block.val[1]'(by simp)).val[0]'(by simp) →
      (∀ k (hk : k < s.val),
        (cur.val[2 + k]'(by simp; omega)).val[0]'(by simp) = words.val[k]'(by simp; omega)) →
      ∃ block1 : Array (Array U64 1#usize) 17#usize,
        slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0
          { start := s, «end» := 6#usize } cur 0#usize words = ok block1 ∧
        (block1.val[0]'(by simp)).val[0]'(by simp) = (block.val[0]'(by simp)).val[0]'(by simp) ∧
        (block1.val[1]'(by simp)).val[0]'(by simp) = (block.val[1]'(by simp)).val[0]'(by simp) ∧
        (∀ k (hk : k < 6),
          (block1.val[2 + k]'(by simp; omega)).val[0]'(by simp) = words.val[k]'(by simp; omega)) by
    exact hgen 6 0#usize block (by decide) rfl rfl rfl (fun _ hk => by change _ < 0 at hk; omega)
  intro rem
  induction rem with
  | zero =>
    intro s cur hs hrem h0 h1 hprev
    refine ⟨cur, ?_, h0, h1, fun k hk => hprev k (by omega)⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0
    apply loop_step_done
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0.body
    dsimp only
    rw [range_next_none (by change ¬ s.val < 6; omega), bind_ok_pair]
  | succ rem ih =>
    intro s cur hs hrem h0 h1 hprev
    have hlt : s.val < (6#usize : Usize).val := by change s.val < 6; omega
    obtain ⟨w, hw, hwv⟩ := of_wp (e := Array.index_usize words s)
      (P := fun v => v = words.val[s.val]'(by simp; omega)) (by step; assumption)
    obtain ⟨idx, hidx, hidxv⟩ := of_wp (e := 2#usize + s)
      (P := fun u => u.val = 2 + s.val) (by step; omega)
    have hmut_b : Array.index_mut_usize cur idx =
        ok (cur.val[idx.val]'(by simp; omega), fun x => cur.set idx x) := by
      unfold Array.index_mut_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize cur idx)
        (P := fun v => v = cur.val[idx.val]'(by simp; omega)) (by step; assumption)
      rw [hv, hvv]; simp
    set a_cur := cur.val[idx.val]'(by simp; omega)
    have hmut_a : Aeneas.Std.Mono.ha_index_mut_usize a_cur 0#usize =
        ok (a_cur.val[0]'(by simp), fun x => a_cur.set 0#usize x) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize a_cur 0#usize)
        (P := fun v => v = a_cur.val[0]'(by simp)) (by step; assumption)
      rw [hv, hvv]; simp
    set cur1 := cur.set idx (a_cur.set 0#usize w)
    set s_next : Usize := ⟨BitVec.ofNat _ (s.val + 1)⟩
    have hs_next_val : s_next.val = s.val + 1 := usize_mk_val (s.val + 1) (by scalar_tac)
    have h0' : (cur1.val[0]'(by simp)).val[0]'(by simp) = (block.val[0]'(by simp)).val[0]'(by simp) := by
      rw [← h0]; simp [cur1, Array.set_val_eq, List.getElem_set_ne (by omega : idx.val ≠ 0)]
    have h1' : (cur1.val[1]'(by simp)).val[0]'(by simp) = (block.val[1]'(by simp)).val[0]'(by simp) := by
      rw [← h1]; simp [cur1, Array.set_val_eq, List.getElem_set_ne (by omega : idx.val ≠ 1)]
    have hprev' : ∀ k (hk : k < s_next.val),
        (cur1.val[2 + k]'(by simp; omega)).val[0]'(by simp) = words.val[k]'(by simp; omega) := by
      intro k hk
      by_cases hkeq : k = s.val
      · subst hkeq
        have heq : 2 + s.val = idx.val := by omega
        simp [cur1, Array.set_val_eq, ← heq, hwv]
      · rw [← hprev k (by omega)]
        simp [cur1, Array.set_val_eq, List.getElem_set_ne (by omega : idx.val ≠ 2 + k)]
    obtain ⟨block1, hrest, hb0, hb1, hbprev⟩ := ih s_next cur1 (by omega) (by omega) h0' h1' hprev'
    refine ⟨block1, ?_, hb0, hb1, hbprev⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0
    apply loop_step_cont (a' := ({ start := s_next, «end» := 6#usize }, cur1))
    · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0_loop0.body
      dsimp only
      rw [range_next_some hlt, bind_ok_pair]; dsimp only
      rw [hw, bind_ok, hidx, bind_ok, hmut_b, bind_ok_pair, hmut_a, bind_ok_pair]
    · exact hrest

private theorem run_loop1_idle_spec
    (wh : slh_dsa.address.WotsHash)
    (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure)
    (pk_seed : Array U8 16#usize) (vAdrs : Adrs)
    (init_vals : Slice (Array U8 16#usize))
    (start steps : Slice U32)
    (hlen_st : start.val.length = init_vals.val.length)
    (hlen_sp : steps.val.length = init_vals.val.length)
    (hsteps_lt : init_vals.val.length < 2 ^ 32)
    (hbounds : ∀ j (hj : j < init_vals.val.length),
      (start.val[j]'(by omega)).val + (steps.val[j]'(by omega)).val < 2 ^ 32)
    (hwh_layer : wh.layer_adrs.val.val = vAdrs.layer)
    (hwh_tree_hi : wh.tree_adrs_high.val = 0#u32)
    (hwh_tree_lo : wh.tree_adrs_low.val.val = vAdrs.tree)
    (hwh_type : wh.type_const.val.val = vAdrs.type)
    (hwh_kp : wh.key_pair_adrs.val.val = vAdrs.word1)
    (hwh_ha : wh.hash_adrs.val.val = vAdrs.word3) :
    ∀ (meas : Nat)
      (vals : Slice (Array U8 16#usize))
      (block : Array (Array U64 1#usize) 17#usize)
      (digest : Array (Array U64 1#usize) 4#usize)
      (want : U32) (next : Usize),
      (hvals_len : vals.val.length = init_vals.val.length) →
      next.val ≤ steps.val.length →
      want.val * (steps.val.length + 1) + (steps.val.length - next.val) ≤ meas →
      (core.num.U64.to_le_bytes ((block.val[0]'(by simp)).val[0]'(by simp))).val ++
        (core.num.U64.to_le_bytes ((block.val[1]'(by simp)).val[0]'(by simp))).val = pk_seed.val →
      (∀ j (hj : j < init_vals.val.length),
        chainDone steps want.val next.val j (show j < steps.val.length by omega) →
          arrayToBytes (vals.val[j]'(by omega)) =
            SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
              (arrayToBytes (init_vals.val[j]'hj))
              (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val) →
      (∀ j (hj : j < init_vals.val.length),
        ¬ chainDone steps want.val next.val j (show j < steps.val.length by omega) →
          vals.val[j]'(by omega) = init_vals.val[j]'hj) →
      ∃ out : Slice (Array U8 16#usize),
        slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
          6#usize wh c vals start steps 6#usize 1#usize block digest
          (Array.make 1#usize [none]) want next = ok out ∧
        ∃ hout_len : out.val.length = init_vals.val.length,
        ∀ j (hj : j < init_vals.val.length),
          arrayToBytes (out.val[j]'(by omega)) =
            SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
              (arrayToBytes (init_vals.val[j]'hj))
              (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
  have hsteps_len_eq : steps.length = steps.val.length := rfl
  have hinit_len_eq : init_vals.length = init_vals.val.length := rfl
  intro meas
  induction meas with
  | zero =>
    intro vals block digest want next hvals_len hnext hmeas hpk hdone htodo
    have hwant0 : want.val = 0 := by
      by_contra h
      have h1 : 1 * (steps.val.length + 1) ≤ want.val * (steps.val.length + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    obtain ⟨found, want1, next1, hfind, htrue, hfalse⟩ := find_next_chain_spec steps want next hnext
    have hfound_false : found = false := by
      cases found with
      | false => rfl
      | true => obtain ⟨hwpos, hwle, _⟩ := htrue rfl; omega
    subst hfound_false
    have hall := hfalse rfl
    have h1_eq : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
      UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
    set lanes0 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize := Array.make 1#usize [none]
    have hidx0 : Aeneas.Std.Mono.ha_index_usize lanes0 0#usize = ok none := by
      unfold Aeneas.Std.Mono.ha_index_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes0 0#usize)
        (P := fun v => v = lanes0.val[0]'(by simp)) (by step; assumption)
      rw [hv, hvv]; rfl
    have hloop0 :
        slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
          { start := 0#usize, «end» := 1#usize } wh c vals start steps 6#usize block lanes0 want next false =
        ok (block, lanes0, want1, next1, false) := by
      unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
      apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, block, lanes0, want1, next1, false))
      · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
        dsimp only
        rw [range_next_some (by decide), bind_ok_pair]; dsimp only
        rw [h1_eq, hidx0, bind_ok]
        have hisn : core.option.Option.is_none (none : Option slh_dsa.hashes.shake.Lane) = true := rfl
        simp only [hisn, ↓reduceIte, hfind, bind_ok_triple, Bool.false_eq_true]
      · apply loop_step_done
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
        dsimp only
        rw [range_next_none (by decide), bind_ok_pair]
    refine ⟨vals, ?_, hvals_len, fun j hj => hdone j hj (hall j (by omega))⟩
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
    apply loop_step_done
    unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
    dsimp only
    unfold Aeneas.Std.Mono.range_into_iter
    rw [bind_ok, hloop0, bind_ok_5]
    simp only [Bool.false_eq_true, ↓reduceIte]
  | succ meas ih =>
    intro vals block digest want next hvals_len hnext hmeas hpk hdone htodo
    obtain ⟨found, want1, next1, hfind, htrue, hfalse⟩ := find_next_chain_spec steps want next hnext
    have h1_eq : (⟨BitVec.ofNat _ ((0#usize : Usize).val + 1)⟩ : Usize) = 1#usize :=
      UScalar.eq_of_val_eq (by rw [usize_mk_val ((0#usize : Usize).val + 1) (by scalar_tac)]; rfl)
    set lanes0 : Array (Option slh_dsa.hashes.shake.Lane) 1#usize := Array.make 1#usize [none]
    have hidx0 : Aeneas.Std.Mono.ha_index_usize lanes0 0#usize = ok none := by
      unfold Aeneas.Std.Mono.ha_index_usize
      obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes0 0#usize)
        (P := fun v => v = lanes0.val[0]'(by simp)) (by step; assumption)
      rw [hv, hvv]; rfl
    cases found with
    | false =>
      have hall := hfalse rfl
      have hloop0 :
          slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
            { start := 0#usize, «end» := 1#usize } wh c vals start steps 6#usize block lanes0 want next false =
          ok (block, lanes0, want1, next1, false) := by
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
        apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, block, lanes0, want1, next1, false))
        · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
          dsimp only
          rw [range_next_some (by decide), bind_ok_pair]; dsimp only
          rw [h1_eq, hidx0, bind_ok]
          have hisn : core.option.Option.is_none (none : Option slh_dsa.hashes.shake.Lane) = true := rfl
          simp only [hisn, ↓reduceIte, hfind, bind_ok_triple, Bool.false_eq_true]
        · apply loop_step_done
          unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
          dsimp only
          rw [range_next_none (by decide), bind_ok_pair]
      refine ⟨vals, ?_, hvals_len, fun j hj => hdone j hj (hall j (by omega))⟩
      unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
      apply loop_step_done
      unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
      dsimp only
      unfold Aeneas.Std.Mono.range_into_iter
      rw [bind_ok, hloop0, bind_ok_5]
      simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      obtain ⟨hw1_pos, hw1_le, hn1_lt, hstep_n1, hnot_done_n1, hiff_cd, hmeas_lt⟩ := htrue rfl
      have hn1_iv : next1.val < init_vals.length := by omega
      have hn1_32 : next1.val < 2 ^ 32 := by omega
      have hclos :
          slh_dsa.wots.WotsParams.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
            c (wh, next1) =
          ok { wh with chain_adrs := ⟨⟨BitVec.ofNat 32 next1.val⟩⟩ } := by
        unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
        change (do
          let i1 ← slh_dsa.wots.chain next1
          let u ← zerocopy.byteorder.U32BigEndian.set wh.chain_adrs i1
          ok { wh with chain_adrs := u }) = _
        rw [wots_chain_spec next1 hn1_32]
        simp [zerocopy.byteorder.U32BigEndian.set]
      set adrs1 : slh_dsa.address.WotsHash := { wh with chain_adrs := ⟨⟨BitVec.ofNat 32 next1.val⟩⟩ }
      obtain ⟨s3, hs3⟩ : ∃ s, zerocopy.IntoBytes.as_bytes_4.default adrs1 = ok s := ⟨_, rfl⟩
      have hs3_ba : listU8ToByteArray s3.val = shakeAddress (vAdrs.setChainAddress next1.val) := by
        apply adrs_wots_hash_refines_vcvio adrs1 (vAdrs.setChainAddress next1.val)
          hwh_layer hwh_tree_hi hwh_tree_lo hwh_type hwh_kp
          (by change (⟨BitVec.ofNat 32 next1.val⟩ : U32).val = next1.val; exact u32_mk_val next1.val hn1_32)
          hwh_ha s3 hs3
      have hs3_len : s3.val.length = 32 := by
        have h := congrArg ByteArray.size hs3_ba
        simp [listU8ToByteArray, shakeAddress, Adrs.toBytes, ByteArray.size] at h
        exact h
      set words0 : Array U64 8#usize := Array.repeat 8#usize 0#u64
      obtain ⟨⟨s4, back4⟩, hs4_ok, hs4_len, hback4⟩ := of_wp
        (e := Aeneas.Std.Mono.array_index_mut_range_to words0 { «end» := slh_dsa.hashes.shake.ADRS })
        (P := fun p => p.1.val.length = 4 ∧
          ∀ s' : Slice U64, s'.val.length = 4 → (p.2 s').val = s'.val ++ words0.val.drop 4) (by
          unfold slh_dsa.hashes.shake.ADRS Aeneas.Std.Mono.array_index_mut_range_to
            Aeneas.Std.Mono.slice_index_mut_range_to
          simp only [Array.to_slice_mut]
          step as ⟨sub, back, hsub, hback⟩
          constructor
          · simp_all [List.slice, words0]
          · intro s' hs'
            simp_all [Array.from_slice, List.setSlice!])
      dsimp only at hs4_len hback4
      obtain ⟨s5, hs5_len, hs5_ok, hs5_get⟩ := load_spec s3 s4 (by omega)
      set words1 := back4 s5
      have hwords1_val : words1.val = s5.val ++ words0.val.drop 4 := hback4 s5 (by omega)
      obtain ⟨a_val, ha_val, ha_val_eq⟩ := of_wp (e := Slice.index_usize vals next1)
        (P := fun v => v = vals.val[next1.val]'(by omega)) (by step; assumption)
      have ha_eq_init : a_val = init_vals.val[next1.val]'hn1_iv := by
        rw [ha_val_eq]; exact htodo next1.val hn1_iv hnot_done_n1
      have hadd6 : (slh_dsa.hashes.shake.ADRS + 2#usize : Result Usize) = ok 6#usize := by
        unfold slh_dsa.hashes.shake.ADRS
        obtain ⟨u, hu, huv⟩ := of_wp (e := 4#usize + 2#usize) (P := fun u => u.val = 6) (by step; omega)
        rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
      obtain ⟨⟨s7, back7⟩, hs7_ok, hs7_len, hback7⟩ := of_wp
        (e := Aeneas.Std.Mono.array_index_mut_range words1
          { start := slh_dsa.hashes.shake.ADRS, «end» := 6#usize })
        (P := fun p => p.1.val.length = 2 ∧
          ∀ s' : Slice U64, s'.val.length = 2 →
            (p.2 s').val = words1.val.take 4 ++ s'.val ++ words1.val.drop 6) (by
          unfold slh_dsa.hashes.shake.ADRS Aeneas.Std.Mono.array_index_mut_range
            Aeneas.Std.Mono.slice_index_mut_range
          simp only [Array.to_slice_mut]
          step as ⟨sub, back, hsub, hback⟩
          constructor
          · simp_all [List.slice]
          · intro s' hs'
            simp_all [Array.from_slice, List.setSlice!, List.append_assoc])
      dsimp only at hs7_len hback7
      obtain ⟨s8, hs8_len, hs8_ok, hs8_get⟩ := load_spec (Array.to_slice a_val) s7 (by simp [hs7_len])
      set words2 := back7 s8
      have hwords2_val : words2.val = s5.val ++ s8.val ++ words1.val.drop 6 := by
        rw [hback7 s8 (by omega), hwords1_val, List.take_left' (by omega)]
      obtain ⟨block_ld, hld_ok, hld_0, hld_1, hld_rest⟩ := run_loop1_loop0_loop0_spec block words2
      obtain ⟨st_u, hst_u, hst_eq⟩ := of_wp (e := Slice.index_usize start next1)
        (P := fun v => v = start.val[next1.val]'(by omega)) (by step; assumption)
      obtain ⟨sp_u, hsp_u, hsp_eq⟩ := of_wp (e := Slice.index_usize steps next1)
        (P := fun v => v = steps.val[next1.val]'(by omega)) (by step; assumption)
      have hmut_l0 : Aeneas.Std.Mono.ha_index_mut_usize lanes0 0#usize =
          ok (none, fun x => lanes0.set 0#usize x) := by
        unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize lanes0 0#usize)
          (P := fun v => v = lanes0.val[0]'(by simp)) (by step; assumption)
        rw [hv, hvv]; simp [lanes0]
      obtain ⟨next2, hnext2, hnext2_val⟩ := of_wp (e := next1 + 1#usize)
        (P := fun u => u.val = next1.val + 1) (by
          have := (Slice.len steps).hBounds
          have hlen : (Slice.len steps).val = steps.length := by simp [Slice.len]
          step; omega)
      set lane0 : slh_dsa.hashes.shake.Lane := { chain := next1, hash := st_u, left := sp_u }
      set lanes1 := lanes0.set 0#usize (some lane0)
      have hlanes1_eq : lanes1 = Array.make 1#usize [some lane0] := by
        rw [Aeneas.Std.Array.eq_iff]; simp [lanes1, lanes0, Array.set_val_eq]
      have hidx_l1 : Aeneas.Std.Mono.ha_index_usize lanes1 0#usize = ok (some lane0) := by
        rw [hlanes1_eq]; unfold Aeneas.Std.Mono.ha_index_usize
        obtain ⟨v, hv, hvv⟩ := of_wp (e := Array.index_usize (Array.make 1#usize [some lane0]) 0#usize)
          (P := fun v => v = (Array.make 1#usize [some lane0]).val[0]'(by simp)) (by step; assumption)
        rw [hv, hvv]; rfl
      -- Establish BlockChainInv for block_ld
      have hword_get_adrs : ∀ k (hk : k < 4),
          (core.num.U64.to_le_bytes ((block_ld.val[2 + k]'(by simp; omega)).val[0]'(by simp))).val =
            (s3.val.drop (8 * k)).take 8 := by
        intro k hk
        rw [hld_rest k (by omega)]
        have hw2k : words2.val[k]'(by simp; omega) = s5.val[k]'(by omega) := by
          simp only [hwords2_val, List.append_assoc, List.getElem_append_left (by omega : k < s5.val.length)]
        rw [hw2k, hs5_get k (by omega)]
        have hlen8 : ((s3.val.drop (8 * k)).take 8).length = 8 := by simp [hs3_len]; omega
        have h := u64_to_le_bytes_from_le_bytes_list ((s3.val.drop (8 * k)).take 8) hlen8
        have heq_u64 : u64FromLe8 ((s3.val.drop (8 * k)).take 8) 0 (by omega) =
            u64FromLe8 s3.val (8 * k) (by omega) := by
          unfold u64FromLe8; congr 1; congr 1
          simp [List.getElem_take, List.getElem_drop, Nat.add_comm]
        rw [← heq_u64]; exact h
      have hword_get_val : ∀ k (hk : k < 2),
          (core.num.U64.to_le_bytes ((block_ld.val[6 + k]'(by simp; omega)).val[0]'(by simp))).val =
            (a_val.val.drop (8 * k)).take 8 := by
        intro k hk
        have hld' : (block_ld.val[6 + k]'(by simp; omega)).val[0]'(by simp) =
            words2.val[4 + k]'(by simp; omega) := by
          simpa [show 2 + (4 + k) = 6 + k by omega] using hld_rest (4 + k) (by omega)
        rw [hld']
        have hw2k : words2.val[4 + k]'(by simp; omega) = s8.val[k]'(by omega) := by
          have h4k : 4 + k < (s5.val ++ s8.val).length := by simp [hs5_len, hs8_len]; omega
          simp only [hwords2_val, List.getElem_append_left h4k]
          rw [List.getElem_append_right (by omega)]
          have hsub : 4 + k - s5.val.length = k := by omega
          simp [hsub]
        rw [hw2k, hs8_get k (by omega)]
        have hlen8 : ((a_val.val.drop (8 * k)).take 8).length = 8 := by simp; omega
        have h := u64_to_le_bytes_from_le_bytes_list ((a_val.val.drop (8 * k)).take 8) hlen8
        have heq_u64 : u64FromLe8 ((a_val.val.drop (8 * k)).take 8) 0 (by omega) =
            u64FromLe8 a_val.to_slice.val (8 * k) (by simp; omega) := by
          unfold u64FromLe8; congr 1; congr 1
          simp [List.getElem_take, List.getElem_drop, Nat.add_comm]
        rw [← heq_u64]; exact h
      have hinv_ld : BlockChainInv pk_seed vAdrs block_ld next1.val a_val.val := by
        refine ⟨by simp, ?_, ?_, ?_⟩
        · rw [hld_0, hld_1]; exact hpk
        · rw [hword_get_adrs 0 (by decide), hword_get_adrs 1 (by decide),
              hword_get_adrs 2 (by decide), hword_get_adrs 3 (by decide)]
          have hslice28 :
              ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8 ++ (s3.val.drop 16).take 8 ++
                ((s3.val.drop 24).take 8).take 4) = s3.val.take 28 := by
            apply List.ext_getElem
            · simp [hs3_len]
            · intro i hi1 hi2
              have hi : i < 28 := by simp [hs3_len] at hi2; exact hi2
              have hlen1 : ((s3.val.drop 0).take 8).length = 8 := by simp [hs3_len]
              have hlen2 : ((s3.val.drop 8).take 8).length = 8 := by simp [hs3_len]
              have hlen3 : ((s3.val.drop 16).take 8).length = 8 := by simp [hs3_len]
              by_cases h1 : i < 8
              · simp only [List.append_assoc, List.getElem_append_left (by omega : i < ((s3.val.drop 0).take 8).length),
                  List.getElem_take, List.getElem_drop, Nat.zero_add]
              · by_cases h2 : i < 16
                · have ha : i < ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8).length := by simp [hlen2]; omega
                  have hb : i < ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8 ++ (s3.val.drop 16).take 8).length := by
                    simp [hlen2, hlen3]; omega
                  simp only [List.getElem_append_left hb, List.getElem_append_left ha,
                    List.getElem_append_right (by omega : ((s3.val.drop 0).take 8).length ≤ i),
                    List.getElem_take, List.getElem_drop, hlen1]
                  congr 1; omega
                · by_cases h3 : i < 24
                  · have hb : i < ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8 ++ (s3.val.drop 16).take 8).length := by
                      simp [hlen2, hlen3]; omega
                    simp only [List.getElem_append_left hb,
                      List.getElem_append_right (by simp [hlen2]; omega :
                        ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8).length ≤ i),
                      List.getElem_take, List.getElem_drop, List.length_append, hlen1, hlen2]
                    congr 1; omega
                  · simp only [List.getElem_append_right (by simp [hlen2, hlen3]; omega :
                        ((s3.val.drop 0).take 8 ++ (s3.val.drop 8).take 8 ++ (s3.val.drop 16).take 8).length ≤ i),
                      List.getElem_take, List.getElem_drop, List.length_append, hlen1, hlen2, hlen3]
                    congr 1; omega
          rw [hslice28]
          rw [← hs3_ba]
          unfold listU8ToByteArray
          apply ByteArray.ext
          simp [List.map_take]
        · rw [hword_get_val 0 (by decide), hword_get_val 1 (by decide)]
          have h16 : (a_val.val.drop 0).take 8 ++ (a_val.val.drop 8).take 8 = a_val.val := by
            have hdrop : (a_val.val.drop 8).take 8 = a_val.val.drop 8 :=
              List.take_of_length_le (by simp)
            rw [List.drop_zero, hdrop, List.take_append_drop]
          exact h16
      -- Patch block_ld with lane0.hash = st_u
      obtain ⟨block1, hpatch, hinv1, hbw1⟩ :=
        block_patch_hash_step pk_seed vAdrs block_ld next1.val a_val.val st_u hinv_ld
      -- Prove run_loop1_loop0 returns (block1, lanes1, want1, next2, true)
      have hloop0 :
          slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
            { start := 0#usize, «end» := 1#usize } wh c vals start steps 6#usize block lanes0 want next false =
          ok (block1, lanes1, want1, next2, true) := by
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0
        apply loop_step_cont (a' := ({ start := 1#usize, «end» := 1#usize }, block1, lanes1, want1, next2, true))
        · unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
          dsimp only
          rw [range_next_some (by decide), bind_ok_pair]; dsimp only
          rw [h1_eq, hidx0, bind_ok]
          have hisn : core.option.Option.is_none (none : Option slh_dsa.hashes.shake.Lane) = true := rfl
          simp only [hisn, ↓reduceIte, hfind, bind_ok_triple]
          rw [wots_hash_clone_eq, bind_ok, hclos, bind_ok]
          unfold slh_dsa.address.WotsHash.Insts.CoreConvertAsRefSliceU8.as_ref
          rw [hs3, bind_ok, hs4_ok, bind_ok_pair, hs5_ok, bind_ok, ha_val, bind_ok]
          unfold Aeneas.Std.Mono.ha_as_slice
          rw [bind_ok, hadd6, bind_ok, hs7_ok, bind_ok_pair, hs8_ok, bind_ok]
          unfold Aeneas.Std.Mono.range_into_iter
          rw [bind_ok, hld_ok, bind_ok, hst_u, bind_ok, hsp_u, bind_ok,
              hmut_l0, bind_ok_pair, hnext2, bind_ok, hidx_l1, bind_ok]
          exact hpatch (fun b => ok (cont (({ start := 1#usize, «end» := 1#usize } : core.ops.range.Range Usize), b, lanes1, want1, next2, true)))
        · apply loop_step_done
          unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1_loop0.body
          dsimp only
          rw [range_next_none (by decide), bind_ok_pair]
      -- Run the first hash step for lane0
      have hbd_n1 := hbounds next1.val hn1_iv
      have hsp_pos : 0 < sp_u.val := by rw [hsp_eq]; omega
      have hst_lt : st_u.val + 1 < 2 ^ 32 := by rw [hst_eq]; omega
      obtain ⟨vals1, block2, digest1, lanes2, next_x, hstep, hvals1_len, _, hnext_eq, hinv2, hlast, hmore⟩ :=
        run_one_hash_step pk_seed vAdrs vals block1 digest lane0 a_val.val
          (show lane0.chain.val < vals.val.length by change next1.val < vals.val.length; omega) hst_lt hsp_pos hinv1 hbw1
      have hstep_body :
          slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
            6#usize wh c start steps 6#usize 1#usize vals block digest lanes0 want next =
          ok (cont (vals1, block2, digest1, lanes2, want1, next2)) := by
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1.body
        unfold Aeneas.Std.Mono.range_into_iter
        rw [bind_ok, hloop0, bind_ok_5]
        simp only [↓reduceIte]
        rw [hlanes1_eq]
        have hstep' := hstep (fun s5 b2 d1 l2 => ok (cont (s5, b2, d1, l2, want1, next2) : ControlFlow _ (Slice (Array U8 16#usize))))
        simpa [Aeneas.Std.Mono.range_into_iter, bind_ok] using hstep'
      -- Now split on sp_u.val = 1 vs sp_u.val > 1
      by_cases hsp1 : sp_u.val = 1
      · obtain ⟨hlanes2, hval_idx, hval_other⟩ := hlast hsp1
        have hdone1 : ∀ j (hj : j < init_vals.length),
            chainDone steps want1.val next2.val j (by omega) →
              arrayToBytes (vals1.val[j]'(by omega)) =
                SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
                  (arrayToBytes (init_vals.val[j]'hj))
                  (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
          intro j hj hcd
          rw [hnext2_val, hiff_cd j (by omega)] at hcd
          by_cases hjeq : j = next1.val
          · subst hjeq
            apply bytes16_eq_of_ba
            rw [bytesToByteArray_arrayToBytes, hval_idx]
            have hsp_is_1 : (steps.val[next1.val]'(by omega)).val = 1 := by rw [← hsp_eq]; exact hsp1
            rw [hsp_is_1, ← hst_eq]
            erw [chain_step_front, SLHDSA.chain_zero]
            have ha_bytes : arrayToBytes (init_vals.val[next1.val]'hn1_iv) = listU8ToBytes16 a_val.val hinv1.1 := by
              apply bytes16_eq_of_ba
              rw [bytesToByteArray_arrayToBytes, bytesToByteArray_listU8ToBytes16, ha_eq_init]
            rw [ha_bytes, ← hnext_eq, bytesToByteArray_listU8ToBytes16]
          · rcases hcd with hcd_old | hjeq'
            · rw [hval_other j (show j < vals.val.length by omega) hjeq]; exact hdone j hj hcd_old
            · exact False.elim (hjeq hjeq')
        have htodo1 : ∀ j (hj : j < init_vals.val.length),
            ¬ chainDone steps want1.val next2.val j (show j < steps.val.length by omega) →
              vals1.val[j]'(by omega) = init_vals.val[j]'hj := by
          intro j hj hncd
          rw [hnext2_val, hiff_cd j (by omega)] at hncd
          have hjeq : j ≠ next1.val := fun h => hncd (Or.inr h)
          rw [hval_other j (show j < vals.val.length by omega) hjeq]
          exact htodo j hj (fun h => hncd (Or.inl h))
        obtain ⟨out, hout, hout_len, hout_spec⟩ :=
          ih vals1 block2 digest1 want1 next2 (by omega) (by omega)
            (by rw [hnext2_val]; rw [hsteps_len_eq] at hmeas_lt; omega) hinv2.2.1 hdone1 htodo1
        refine ⟨out, ?_, hout_len, hout_spec⟩
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
        apply loop_step_cont (a' := (vals1, block2, digest1, lanes2, want1, next2))
        · exact hstep_body
        · rw [hlanes2]; exact hout
      · obtain ⟨hvals1_eq, hlanes2⟩ := hmore (by change sp_u.val > 1; omega)
        set rem : Nat := sp_u.val - 2
        have hrem_eq : rem + 1 = sp_u.val - 1 := by omega
        set h1 : U32 := ⟨BitVec.ofNat 32 (st_u.val + 1)⟩
        have hh1_val : h1.val = st_u.val + 1 := u32_mk_val (st_u.val + 1) hst_lt
        have hlanes2' : lanes2 = Array.make 1#usize [some {
            chain := next1, hash := h1, left := ⟨BitVec.ofNat 32 (rem + 1)⟩ }] := by
          rw [hlanes2]; simp only [lane0, h1, hrem_eq]
        obtain ⟨vals_fin, block_fin, digest_fin, hact_eq, hlen_fin, hpk_fin, hval_fin, hother_fin⟩ :=
          run_loop1_active_reduce wh c pk_seed vAdrs start steps want1 next2 rem
            vals block2 digest1 next1 h1 next_x (show next1.val < vals.val.length by omega)
            (by rw [hh1_val, hst_eq, hrem_eq, hsp_eq]; omega) hinv2
        have hdone1 : ∀ j (hj : j < init_vals.val.length),
            chainDone steps want1.val next2.val j (show j < steps.val.length by omega) →
              arrayToBytes (vals_fin.val[j]'(by omega)) =
                SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
                  (arrayToBytes (init_vals.val[j]'hj))
                  (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
          intro j hj hcd
          rw [hnext2_val, hiff_cd j (by omega)] at hcd
          by_cases hjeq : j = next1.val
          · subst hjeq
            rw [hval_fin, hnext_eq, hh1_val]
            have hsp_eq' : rem + 1 + 1 = (steps.val[next1.val]'(by omega)).val := by rw [← hsp_eq]; omega
            rw [← hsp_eq', ← hst_eq]
            have ha_bytes : listU8ToBytes16 a_val.val hinv1.1 = arrayToBytes (init_vals.val[next1.val]'hn1_iv) := by
              apply bytes16_eq_of_ba
              rw [bytesToByteArray_listU8ToBytes16, bytesToByteArray_arrayToBytes, ha_eq_init]
            rw [ha_bytes]
            erw [← chain_step_front]
          · rcases hcd with hcd_old | hjeq'
            · rw [hother_fin j (show j < vals.val.length by omega) hjeq]; exact hdone j hj hcd_old
            · exact False.elim (hjeq hjeq')
        have htodo1 : ∀ j (hj : j < init_vals.val.length),
            ¬ chainDone steps want1.val next2.val j (show j < steps.val.length by omega) →
              vals_fin.val[j]'(by omega) = init_vals.val[j]'hj := by
          intro j hj hncd
          rw [hnext2_val, hiff_cd j (by omega)] at hncd
          have hjeq : j ≠ next1.val := fun h => hncd (Or.inr h)
          rw [hother_fin j (show j < vals.val.length by omega) hjeq]
          exact htodo j hj (fun h => hncd (Or.inl h))
        obtain ⟨out, hout, hout_len, hout_spec⟩ :=
          ih vals_fin block_fin digest_fin want1 next2 (by omega) (by omega)
            (by rw [hnext2_val]; rw [hsteps_len_eq] at hmeas_lt; omega) hpk_fin hdone1 htodo1
        refine ⟨out, ?_, hout_len, hout_spec⟩
        unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
        apply loop_step_cont (a' := (vals1, block2, digest1, lanes2, want1, next2))
        · exact hstep_body
        · rw [hvals1_eq, hlanes2']
          exact hact_eq.trans hout

theorem f_chains_refines_vcvio
    (pk_seed : Array U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.WotsHash) (vAdrs : Adrs)
    (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure)
    (vals : Slice (Array U8 16#usize)) (start steps : Slice U32)
    (hlen_st : start.val.length = vals.val.length)
    (hlen_sp : steps.val.length = vals.val.length)
    (hvals_lt : vals.val.length < 2 ^ 32)
    (hbounds : ∀ j (hj : j < vals.val.length),
      (start.val[j]'(by omega)).val + (steps.val[j]'(by omega)).val < 2 ^ 32)
    (hwh_layer : adrs.layer_adrs.val.val = vAdrs.layer)
    (hwh_tree_hi : adrs.tree_adrs_high.val = 0#u32)
    (hwh_tree_lo : adrs.tree_adrs_low.val.val = vAdrs.tree)
    (hwh_type : adrs.type_const.val.val = vAdrs.type)
    (hwh_kp : adrs.key_pair_adrs.val.val = vAdrs.word1)
    (hwh_ha : adrs.hash_adrs.val.val = vAdrs.word3) :
    ∃ out : Slice (Array U8 16#usize),
      slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_chains ht adrs c vals start steps = ok out ∧
      ∃ hout_len : out.val.length = vals.val.length,
      ∀ j (hj : j < vals.val.length),
        arrayToBytes (out.val[j]'(by omega)) =
          SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
            (arrayToBytes (vals.val[j]'hj))
            (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
  have h16 : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE.val = 16 := by
    unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hpar1 : typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE = 1#usize := by
    unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hmsg6 : (2#usize + slh_dsa.hashes.shake.ADRS : Result Usize) = ok 6#usize := by
    unfold slh_dsa.hashes.shake.ADRS
    obtain ⟨u, hu, huv⟩ := of_wp (e := 2#usize + 4#usize) (P := fun u => u.val = 6) (by step; omega)
    rw [hu]; congr 1; exact UScalar.eq_of_val_eq huv
  obtain ⟨block0, htpl_splat, hb0, hb1⟩ := template_splat_spec pk_seed ht hinv
  have hpk_block0 :
      (core.num.U64.to_le_bytes ((block0.val[0]'(by simp)).val[0]'(by simp))).val ++
        (core.num.U64.to_le_bytes ((block0.val[1]'(by simp)).val[0]'(by simp))).val = pk_seed.val := by
    rw [hb0, hb1]
    have h0 := u64_to_le_bytes_from_le_bytes_list (pk_seed.val.take 8) (by simp)
    have h1 := u64_to_le_bytes_from_le_bytes_list (pk_seed.val.drop 8) (by simp)
    have heq0 : u64FromLe8 (pk_seed.val.take 8) 0 (by simp) =
        u64FromLe8 pk_seed.val 0 (by rw [pk_seed.property]; decide) := by
      unfold u64FromLe8; congr 1; congr 1; simp
    have heq1 : u64FromLe8 (pk_seed.val.drop 8) 0 (by simp) =
        u64FromLe8 pk_seed.val 8 (by rw [pk_seed.property]; decide) := by
      unfold u64FromLe8; congr 1; congr 1; simp [List.getElem_drop, Nat.add_comm]
    rw [← heq0, ← heq1, h0, h1, List.take_append_drop]
  obtain ⟨digest0, hdig0⟩ : ∃ d : Array (Array U64 1#usize) 4#usize,
      (Aeneas.Std.Mono.ha_default : Result (Array (Array U64 1#usize) 4#usize)) = ok d :=
    ⟨Array.repeat 4#usize (Array.repeat 1#usize 0#u64), by
      simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]⟩
  have hlanes0 : (Aeneas.Std.Mono.ha_default : Result (Array (Option slh_dsa.hashes.shake.Lane) 1#usize)) =
      ok (Array.make 1#usize [none]) := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default]
    rfl
  obtain ⟨want0, hwant0, hwant0_max⟩ := run_loop0_spec steps
  have hdone0 : ∀ j (hj : j < vals.val.length),
      chainDone steps want0.val (0#usize : Usize).val j (show j < steps.val.length by omega) →
        arrayToBytes (vals.val[j]'hj) =
          SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
            (arrayToBytes (vals.val[j]'hj))
            (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
    intro j hj hcd
    have hle := hwant0_max j (show j < steps.val.length by omega)
    have h0 : (steps.val[j]'(by omega)).val = 0 := by
      unfold chainDone at hcd
      have hz : (0#usize : Usize).val = 0 := rfl
      rw [hz] at hcd; omega
    rw [h0]; rfl
  obtain ⟨out, hout, hout_len, hout_spec⟩ :=
    run_loop1_idle_spec adrs c pk_seed vAdrs vals start steps hlen_st hlen_sp hvals_lt hbounds
      hwh_layer hwh_tree_hi hwh_tree_lo hwh_type hwh_kp hwh_ha
      (want0.val * (steps.val.length + 1) + steps.val.length)
      vals block0 digest0 want0 0#usize rfl (Nat.zero_le _) (by simp) hpk_block0 hdone0 (fun _ _ _ => rfl)
  refine ⟨out, ?_, hout_len, hout_spec⟩
  unfold slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite.f_chains
    keccak.Keccak.with_backend_1
    slh_dsa.hashes.shake.Chains.Insts.KeccakBackendsBackendClosure.call_once
  rw [h16]; dsimp only
  unfold slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run
  rw [hmsg6, bind_ok]
  have hts : (do
      let block ← (do
        let a ← slh_dsa.hashes.shake.template ht.pk_seed 2#usize 2#usize
        slh_dsa.hashes.shake.splat a)
      let digest ← (Aeneas.Std.Mono.ha_default : Result (Array (Array U64 1#usize) 4#usize))
      let lanes ← (Aeneas.Std.Mono.ha_default : Result (Array (Option slh_dsa.hashes.shake.Lane) 1#usize))
      let iter ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := Slice.len steps }
      let want ← slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop0 iter steps 0#u32
      let out ← slh_dsa.hashes.shake.ChainsUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.run_loop1
        6#usize adrs c vals start steps 6#usize typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE
        block digest lanes want 0#usize
      ok out) = ok out := by
    rw [htpl_splat, bind_ok, hdig0, bind_ok, hlanes0, bind_ok]
    unfold Aeneas.Std.Mono.range_into_iter
    rw [bind_ok, hwant0, bind_ok, hpar1, hout, bind_ok]
  simpa [bind_assoc] using hts


end SlhDsaExtracted.ChainsSpec

