import SlhDsaExtracted.Funs
import SlhDsaExtracted.ShakeSpec
import SlhDsaExtracted.HashSuiteSpec
import SlhDsaExtracted.UtilSpec
import HashSig.SLHDSA.Wots
import HashSig.SLHDSA.Concrete.FIPS

/-!
# SLH-DSA-SHAKE-128s Serial Chain Refinement

Proves panic-freedom and exact VCVio refinement for the serial WOTS+ chain:
- `f_chains_refines_vcvio`: Serial `f_chains.default` against `SLHDSA.chain`
-/

set_option maxHeartbeats 3200000

namespace SlhDsaExtracted.ChainsSpec

open Aeneas Aeneas.Std Result ControlFlow
open slh_dsa_extract_harness
open SlhDsaExtracted.DecodeSpec
open SlhDsaExtracted.ShakeSpec
open SlhDsaExtracted.HashSuiteSpec
open SlhDsaExtracted.UtilSpec
open SLHDSA SLHDSA.Concrete

private abbrev p128s : Params := FipsParameterSet.SLHDSA_SHAKE_128s.params
private abbrev shake128sPrims : SLHDSA.Primitives p128s := approvedPrimitives .SLHDSA_SHAKE_128s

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

/-! ## U32 range helper -/

private theorem range_next_u32_some {s e : U32} (h : s.val < e.val) :
    ∃ s1 : U32, s1.val = s.val + 1 ∧
      Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
        ok (some s, { start := s1, «end» := e }) := by
  have he : e.val < 2 ^ 32 := e.hBounds
  obtain ⟨s1, hs1_eq, hs1_val⟩ :=
    of_wp (e := s + 1#u32) (P := fun u => u.val = s.val + 1) (by step; omega)
  refine ⟨s1, hs1_val, ?_⟩
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : s < e := h
  simp [hlt, hs1_eq, bind_ok]

private theorem range_next_u32_none {s e : U32} (h : ¬ s.val < e.val) :
    Aeneas.Std.Mono.range_next_u32 { start := s, «end» := e } =
      ok (none, { start := s, «end» := e }) := by
  unfold Aeneas.Std.Mono.range_next_u32
  have hlt : ¬ (s < e) := h
  simp [hlt]

/-! ## Chain splitting lemma -/

theorem chain_split_first {p : Params} (prims : Primitives p)
    (pk : prims.PkSeed) (adrs : Adrs) (x : prims.Y) (s k : ℕ) :
    chain prims pk adrs x s (k + 1) =
      chain prims pk adrs (prims.F pk (adrs.setHashAddress s) x) (s + 1) k := by
  induction k generalizing x with
  | zero =>
    simp [chain_succ, chain_zero]
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 from by ring]
    rw [chain_succ]
    rw [ih]
    rw [chain_succ]
    ring_nf

/-! ## BigEndian.set spec -/

private theorem big_endian_set_val (u : zerocopy.byteorder.U32) (v : U32) :
    ∃ r : zerocopy.byteorder.U32, zerocopy.byteorder.U32BigEndian.set u v = ok r ∧ r.val.val = v.val := by
  obtain ⟨r, hr, hrv⟩ := of_wp (e := zerocopy.byteorder.U32BigEndian.set u v)
    (P := fun r => r.val.val = v.val) (by
      unfold zerocopy.byteorder.U32BigEndian.set
      step*)
  exact ⟨r, hr, hrv⟩

/-! ## Primitives.F = shakeF -/

private theorem prims_F_eq_shakeF (pk : Bytes 16) (adrs : Adrs) (m : Bytes 16) :
    shake128sPrims.F pk adrs m = shakeF pk adrs m := by
  unfold Primitives.F shake128sPrims approvedPrimitives shakePrimitives shakeThash
  rfl

/-! ## Clone helpers -/

private theorem cloneListLen_eq_of_id {T : Type _} [Aeneas.Std.Mono.MonoClone T]
    (hcl : ∀ x : T, Aeneas.Std.Mono.MonoClone.clone x = ok x) :
    ∀ (l : List T), Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone l = ok ⟨l, rfl⟩
  | [] => rfl
  | x :: xs => by
    unfold Aeneas.Std.Mono.cloneListLen
    rw [hcl x, bind_ok, cloneListLen_eq_of_id hcl xs, bind_ok]

private theorem ha_clone_u8_array (a : Array Std.U8 16#usize) :
    Aeneas.Std.Mono.ha_clone a = ok a := by
  unfold Aeneas.Std.Mono.ha_clone Aeneas.Std.Mono.MonoClone.clone
  dsimp only [Aeneas.Std.Mono.instMonoCloneArray]
  rw [cloneListLen_eq_of_id (fun _ : Std.U8 => rfl) a.val, bind_ok]
  congr 1; exact (Array.eq_iff _ _).mpr (by simp)

/-! ## Inner loop spec (default_loop0_loop0) -/

/-- The inner chain loop iterates j from j_start to end_val, applying f_1 at each step.
This computes SLHDSA.chain on the element at position i. -/
private theorem inner_loop_spec
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (vChainAdrs : Adrs) :
    ∀ (k : Nat) (j_start end_val : U32) (vals : Slice (Array Std.U8 16#usize))
    (i : Usize) (hi : i.val < vals.val.length)
    (adrs : slh_dsa.address.WotsHash)
    (hj_k : j_start.val + k = end_val.val)
    (hlayer : adrs.layer_adrs.val.val = vChainAdrs.layer)
    (htree_hi : adrs.tree_adrs_high.val = 0#u32)
    (htree_lo : adrs.tree_adrs_low.val.val = vChainAdrs.tree)
    (htype : adrs.type_const.val.val = vChainAdrs.type)
    (hkp : adrs.key_pair_adrs.val.val = vChainAdrs.word1)
    (hch : adrs.chain_adrs.val.val = vChainAdrs.word2),
    ∃ vals_out : Slice (Array Std.U8 16#usize),
      slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0
        { start := j_start, «end» := end_val } ht vals i adrs = ok vals_out ∧
      ∃ hlen : vals_out.val.length = vals.val.length,
      (∀ j, j ≠ i.val → vals_out.val[j]? = vals.val[j]?) ∧
      arrayToBytes (vals_out.val[i.val]'(by omega)) =
        SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) vChainAdrs
          (arrayToBytes (vals.val[i.val]'hi)) j_start.val k := by
  intro k
  induction k with
  | zero =>
    intro j_start end_val vals i hi adrs hj_k hlayer htree_hi htree_lo htype hkp hch
    refine ⟨vals, ?_, rfl, fun _ _ => rfl, rfl⟩
    unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0
    apply loop_step_done; dsimp only
    unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0.body
    rw [range_next_u32_none (by omega), bind_ok_pair]
  | succ k ih =>
    intro j_start end_val vals i hi adrs hj_k hlayer htree_hi htree_lo htype hkp hch
    -- Step 1: range produces j_start and advances to j_start + 1
    have hj_lt : j_start.val < end_val.val := by omega
    obtain ⟨j1, hj1_val, hj1_eq⟩ := range_next_u32_some hj_lt
    -- Step 2: BigEndian.set hash_adrs to j_start
    obtain ⟨u_ha, hu_ha_eq, hu_ha_val⟩ := big_endian_set_val adrs.hash_adrs j_start
    -- Step 3: index vals[i]
    have hidx : Slice.index_usize vals i = ok (vals.val[i.val]'hi) := by
      unfold Slice.index_usize
      rw [show (vals[i]? : Option _) = some (vals.val[i.val]'hi) from by
        simp [getElem?_pos, hi]]
    -- Step 4: clone
    have hclone := ha_clone_u8_array (vals.val[i.val]'hi)
    -- Step 5: f_1 applies shakeF
    have hu_ha_val' : u_ha.val.val = j_start.val := hu_ha_val
    have hadrs_h : ∀ s, zerocopy.IntoBytes.as_bytes_4.default
        ({ adrs with hash_adrs := u_ha } : slh_dsa.address.WotsHash) = ok s →
        listU8ToByteArray s.val = shakeAddress (vChainAdrs.setHashAddress j_start.val) :=
      adrs_wots_hash_refines_vcvio _ _ hlayer htree_hi htree_lo htype hkp hch hu_ha_val'
    obtain ⟨a1, ha1_eq, ha1_spec⟩ := f_1_refines_vcvio pk_seed ht hinv
      { adrs with hash_adrs := u_ha }
      (vals.val[i.val]'hi) (vChainAdrs.setHashAddress j_start.val) hadrs_h
    -- Step 6: index_mut_usize gives us the setter
    -- hmut handled inline in body proof
    -- Step 7: compute body step
    -- We trace the body computation to extract the continuation state
    -- without mentioning Slice.set in the goal type
    suffices hsuff : ∃ vals1,
        vals1.val.length = vals.val.length ∧
        (∀ j, j ≠ i.val → vals1.val[j]? = vals.val[j]?) ∧
        vals1.val[i.val]? = some a1 ∧
        slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0.body ht i
          { start := j_start, «end» := end_val } vals adrs =
        ok (cont ({ start := j1, «end» := end_val }, vals1,
            { adrs with hash_adrs := u_ha })) by
      obtain ⟨vals1, hvals1_len, hvals1_other, hvals1_at_i_opt, hbody_step⟩ := hsuff
      have hi1 : i.val < vals1.val.length := hvals1_len ▸ hi
      have hvals1_at_i : vals1.val[i.val]'hi1 = a1 := by
        have h2 := List.getElem?_eq_getElem hi1
        rw [hvals1_at_i_opt] at h2; exact Option.some.inj h2.symm
      obtain ⟨vals_out, hrun_ih, hlen_ih, hother_ih, hspec_ih⟩ :=
        ih j1 end_val vals1 i hi1
          { adrs with hash_adrs := u_ha } (by omega) hlayer htree_hi htree_lo htype hkp hch
      refine ⟨vals_out, ?_, hlen_ih.trans hvals1_len, ?_⟩
      · unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0
        exact loop_step_cont hbody_step hrun_ih
      · constructor
        · intro j hne
          exact (hother_ih j hne).trans (hvals1_other j hne)
        · rw [hspec_ih, hvals1_at_i, ha1_spec, ← prims_F_eq_shakeF, hj1_val]
          exact (chain_split_first _ _ _ _ _ _).symm
    -- Prove the suffices: the body step produces Slice.set vals i a1
    refine ⟨Slice.set vals i a1, ?_, ?_, ?_, ?_⟩
    · -- Length preserved
      simp [Slice.set, Slice.setAtNat]
    · -- Other elements unchanged
      intro j hne
      rw [Slice.set_val_eq]; exact List.getElem?_set_ne (Ne.symm hne)
    · -- Element at i is a1
      rw [Slice.set_val_eq, List.getElem?_set_self (by omega)]
    · -- Body computation trace
      unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0_loop0.body
      rw [hj1_eq, bind_ok_pair]; dsimp only
      rw [hu_ha_eq, bind_ok, hidx, bind_ok, hclone, bind_ok, ha1_eq, bind_ok]
      -- Handle index_mut_usize inline
      show (do
        let r ← Slice.index_mut_usize vals i
        let (_, back) := r
        ok (cont (_, back a1, _))) = _
      unfold Slice.index_mut_usize
      rw [hidx]
      simp only [bind_ok, Bind.bind]

/-! ## f_chains serial refinement -/

theorem f_chains_refines_vcvio
    (pk_seed : Array Std.U8 16#usize) (ht : slh_dsa.hashes.shake.Shake)
    (hinv : ShakeSuiteInv pk_seed ht)
    (adrs : slh_dsa.address.WotsHash) (vAdrs : Adrs)
    (c : slh_dsa.wots.WotsParams.wots_pk_from_sig.closure)
    (vals : Slice (Array Std.U8 16#usize)) (start steps : Slice Std.U32)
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
    ∃ out : Slice (Array Std.U8 16#usize),
      slh_dsa.hashes.HashSuite.f_chains.default ht adrs c vals start steps = ok out ∧
      ∃ hout_len : out.val.length = vals.val.length,
      ∀ j (hj : j < vals.val.length),
        arrayToBytes (out.val[j]'(by omega)) =
          SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
            (arrayToBytes (vals.val[j]'hj))
            (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
  -- Unfold top-level function to do { iter ← range_into_iter ...; loop0 ... }
  have hdefault : slh_dsa.hashes.HashSuite.f_chains.default ht adrs c vals start steps =
      (do
        let iter ← Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := Slice.len vals }
        slh_dsa.hashes.HashSuite.f_chains.default_loop0 iter ht adrs c vals start steps) := by
    unfold slh_dsa.hashes.HashSuite.f_chains.default; rfl
  rw [hdefault]
  -- range_into_iter is just ok, so the bind reduces
  simp only [Aeneas.Std.Mono.range_into_iter, bind_ok]
  -- We prove the outer loop by strong induction on remaining iterations
  set L := vals.val.length with hL_def
  suffices h : ∀ (n : Nat) (s_iter : Usize) (curvals : Slice (Array Std.U8 16#usize))
      (hs : s_iter.val + n = L)
      (hcl : curvals.val.length = L)
      (hdone : ∀ j, (hj : j < s_iter.val) →
        arrayToBytes (curvals.val[j]'(by omega)) =
          SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
            (arrayToBytes (vals.val[j]'(by omega)))
            (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val)
      (horig : ∀ j, (hj : j < L) → s_iter.val ≤ j →
        curvals.val[j]'(by omega) = vals.val[j]'(by omega)),
      ∃ out : Slice (Array Std.U8 16#usize),
        slh_dsa.hashes.HashSuite.f_chains.default_loop0
          { start := s_iter, «end» := Slice.len vals } ht adrs c curvals start steps = ok out ∧
        ∃ hout_len : out.val.length = L,
        ∀ j, (hj : j < L) →
          arrayToBytes (out.val[j]'(by omega)) =
            SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
              (arrayToBytes (vals.val[j]'(by omega)))
              (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val by
    obtain ⟨out, hout, hout_len, hout_spec⟩ := h L 0#usize vals (by simp) rfl
      (by intro j hj; exact absurd hj (by simp [UScalar.val])) (by intro j _ _; rfl)
    exact ⟨out, hout, hout_len, hout_spec⟩
  intro n
  induction n with
  | zero =>
    intro s_iter curvals hs hcl hdone horig
    refine ⟨curvals, ?_, hcl, fun j hj => hdone j (by omega)⟩
    unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0
    apply loop_step_done; dsimp only
    unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0.body
    rw [range_next_none (by simp [Slice.len]; omega), bind_ok_pair]
  | succ n ih =>
    intro s_iter curvals hs hcl hdone horig
    have hs_lt : s_iter.val < L := by omega
    have hs_lt32 : s_iter.val < 2 ^ 32 := by omega
    -- Step 1: range produces s_iter and advances
    -- Step 2: clone address
    have hclone_adrs := wots_hash_clone_eq adrs
    -- Step 3: closure call sets chain_adrs to s_iter
    have hclosure :
      slh_dsa.wots.WotsParams.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
        c (adrs, s_iter) = (do
          let i1 ← slh_dsa.wots.chain s_iter
          let u ← zerocopy.byteorder.U32BigEndian.set adrs.chain_adrs i1
          ok { adrs with chain_adrs := u }) := by
      unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnPairMutWotsHashUsize.call
      rfl
    rw [wots_chain_spec s_iter hs_lt32] at hclosure
    simp only [bind_ok] at hclosure
    obtain ⟨u_chain, hu_chain_eq, hu_chain_val⟩ := big_endian_set_val adrs.chain_adrs ⟨BitVec.ofNat 32 s_iter.val⟩
    rw [hu_chain_eq] at hclosure
    simp only [bind_ok] at hclosure
    have hu_chain_val' : u_chain.val.val = s_iter.val := by
      rw [hu_chain_val, u32_mk_val s_iter.val hs_lt32]
    -- Step 4: read start[s_iter] and steps[s_iter]
    have hs_lt_start : s_iter.val < start.val.length := by omega
    have hs_lt_steps : s_iter.val < steps.val.length := by omega
    have hidx_start : Slice.index_usize start s_iter = ok (start.val[s_iter.val]'hs_lt_start) := by
      unfold Slice.index_usize
      rw [show (start[s_iter]? : Option _) = some (start.val[s_iter.val]'hs_lt_start) from by
        simp [getElem?_pos, hs_lt_start]]
    have hidx_steps : Slice.index_usize steps s_iter = ok (steps.val[s_iter.val]'hs_lt_steps) := by
      unfold Slice.index_usize
      rw [show (steps[s_iter]? : Option _) = some (steps.val[s_iter.val]'hs_lt_steps) from by
        simp [getElem?_pos, hs_lt_steps]]
    -- Step 5: addition start[s_iter] + steps[s_iter]
    have hbound_s := hbounds s_iter.val (by omega)
    obtain ⟨i3, hi3_eq, hi3_val⟩ :=
      of_wp (e := (start.val[s_iter.val]'hs_lt_start) + (steps.val[s_iter.val]'hs_lt_steps))
        (P := fun u : U32 => u.val = (start.val[s_iter.val]'hs_lt_start).val + (steps.val[s_iter.val]'hs_lt_steps).val)
        (by step; omega)
    -- Step 6: inner loop computes chain
    set vChainAdrs := vAdrs.setChainAddress s_iter.val with vChainAdrs_def
    have hi_curvals : s_iter.val < curvals.val.length := by omega
    have horig_s : curvals.val[s_iter.val]'hi_curvals = vals.val[s_iter.val]'(by omega) :=
      horig s_iter.val (by omega) (by omega)
    obtain ⟨vals_inner, hinner_run, hinner_len, hinner_other, hinner_spec⟩ :=
      inner_loop_spec pk_seed ht hinv vChainAdrs
        (steps.val[s_iter.val]'hs_lt_steps).val
        (start.val[s_iter.val]'hs_lt_start)
        i3 curvals s_iter hi_curvals
        { adrs with chain_adrs := u_chain }
        (by omega)
        (by show adrs.layer_adrs.val.val = vChainAdrs.layer
            simp only [vChainAdrs, Adrs.setChainAddress]; exact hwh_layer)
        hwh_tree_hi
        (by show adrs.tree_adrs_low.val.val = vChainAdrs.tree
            simp only [vChainAdrs, Adrs.setChainAddress]; exact hwh_tree_lo)
        (by show adrs.type_const.val.val = vChainAdrs.type
            simp only [vChainAdrs, Adrs.setChainAddress]; exact hwh_type)
        (by show adrs.key_pair_adrs.val.val = vChainAdrs.word1
            simp only [vChainAdrs, Adrs.setChainAddress]; exact hwh_kp)
        (by show u_chain.val.val = vChainAdrs.word2
            simp only [vChainAdrs, Adrs.setChainAddress]; exact hu_chain_val')
    -- Step 7: apply outer IH
    have hinner_len' : vals_inner.val.length = L := hinner_len.trans hcl
    have s1_val : (⟨BitVec.ofNat _ (s_iter.val + 1)⟩ : Usize).val = s_iter.val + 1 :=
      usize_mk_val (s_iter.val + 1) (by have := curvals.property; omega)
    have hdone' : ∀ j, (hj : j < (⟨BitVec.ofNat _ (s_iter.val + 1)⟩ : Usize).val) →
        arrayToBytes (vals_inner.val[j]'(by omega)) =
          SLHDSA.chain shake128sPrims (arrayToBytes pk_seed) (vAdrs.setChainAddress j)
            (arrayToBytes (vals.val[j]'(by omega)))
            (start.val[j]'(by omega)).val (steps.val[j]'(by omega)).val := by
      intro j hj
      rw [s1_val] at hj
      by_cases heq : j = s_iter.val
      · subst heq
        rw [hinner_spec, horig_s]
      · have hj_lt : j < s_iter.val := by omega
        have hget_eq : vals_inner.val[j]? = curvals.val[j]? :=
          hinner_other j heq
        have hget_inner : vals_inner.val[j]'(by omega) = curvals.val[j]'(by omega) := by
          have h1 := List.getElem?_eq_getElem (α := Array Std.U8 16#usize)
            (by omega : j < vals_inner.val.length)
          have h2 := List.getElem?_eq_getElem (α := Array Std.U8 16#usize)
            (by omega : j < curvals.val.length)
          rw [h1, h2] at hget_eq
          exact Option.some.inj hget_eq
        rw [hget_inner]
        exact hdone j hj_lt
    have horig' : ∀ j, (hj : j < L) → (⟨BitVec.ofNat _ (s_iter.val + 1)⟩ : Usize).val ≤ j →
        vals_inner.val[j]'(by omega) = vals.val[j]'(by omega) := by
      intro j hj hge
      rw [s1_val] at hge
      have hne : j ≠ s_iter.val := by omega
      have hget_eq : vals_inner.val[j]? = curvals.val[j]? :=
        hinner_other j hne
      have hget_inner : vals_inner.val[j]'(by omega) = curvals.val[j]'(by omega) := by
          have h1 := List.getElem?_eq_getElem (α := Array Std.U8 16#usize)
            (by omega : j < vals_inner.val.length)
          have h2 := List.getElem?_eq_getElem (α := Array Std.U8 16#usize)
            (by omega : j < curvals.val.length)
          rw [h1, h2] at hget_eq
          exact Option.some.inj hget_eq
      rw [hget_inner]
      exact horig j hj (by omega)
    obtain ⟨out, hout, hout_len, hout_spec⟩ :=
      ih ⟨BitVec.ofNat _ (s_iter.val + 1)⟩ vals_inner (by rw [s1_val]; omega) hinner_len' hdone' horig'
    refine ⟨out, ?_, hout_len, hout_spec⟩
    -- Execution trace: step outer loop body, then continue with IH
    unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0
    apply loop_step_cont
      (a' := ({ start := ⟨BitVec.ofNat _ (s_iter.val + 1)⟩, «end» := Slice.len vals }, vals_inner))
    · dsimp only
      unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0.body
      rw [range_next_some (by simp [Slice.len]; omega), bind_ok_pair]
      dsimp only
      rw [hclone_adrs, bind_ok, hclosure, bind_ok]
      rw [hidx_start, bind_ok, hidx_steps, bind_ok]
      rw [hi3_eq, bind_ok]
      simp only [Aeneas.Std.Mono.range_into_iter, bind_ok]
      rw [hinner_run, bind_ok]
    · unfold slh_dsa.hashes.HashSuite.f_chains.default_loop0 at hout
      exact hout

end SlhDsaExtracted.ChainsSpec
