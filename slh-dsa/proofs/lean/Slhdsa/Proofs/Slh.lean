import Slhdsa.Proofs.Ht
import Slhdsa.Proofs.HashMsg
open Aeneas Aeneas.Std Result

/-! SLH-DSA key generation, signing and verification (FIPS 205 §9, §10),
for any valid parameter set. The key lengths are hypotheses here because the
generic Rust functions take slices; `Proofs/Sets.lean` discharges them for
the six typed instances. -/

namespace slhdsa

@[local step]
theorem extend_spec (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.length + s.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  rw [dite_eq_left h]
  apply WP.spec_bind (@List.clone_spec _ core.clone.CloneU8.clone s.val (by intros; rfl))
  intro l hl
  simp [hl]

theorem and_mask_val (x m : U64) (n : Nat) (hm : m.val = 2 ^ n - 1) :
    (x &&& m).val = x.val % 2 ^ n := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

/-- `u64::MAX >> (64 - b)` is the mask of the low `b` bits. -/
theorem max_shr_val (b : Nat) (h1 : 1 ≤ b) (h2 : b ≤ 64) :
    (2 ^ 64 - 1) >>> (64 - b) = 2 ^ b - 1 := by
  have hq : 0 < 2 ^ (64 - b) := by positivity
  have he : 2 ^ 64 = 2 ^ b * 2 ^ (64 - b) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hb : 0 < 2 ^ b := by positivity
  rw [Nat.shiftRight_eq_div_pow, he]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul]; have := Nat.le_mul_of_pos_left (2 ^ (64 - b)) hb; omega
  · have : 2 ^ b - 1 + 1 = 2 ^ b := by omega
    rw [this]; have := Nat.mul_pos hb hq; omega

@[step]
theorem digest_tree_spec (p : params.Params) (digest : Slice U8) (hv : (paramsS p).Valid)
    (h : digest.length = p.m.val) :
    slh.digest_tree p digest ⦃ r => r.val = Spec.digestTree (paramsS p) (bytes digest.val) ∧
      r.val < 2 ^ (p.h.val - p.hp.val) ⦄ := by
  have hm := hv.m_eq
  simp only [paramsS_m] at hm
  unfold slh.digest_tree
  step*
  all_goals try (simp [Slice.length, *]; omega; done)
  subst o_post s_post
  step*
  have hm6 : i6.val = 2 ^ i4.val - 1 := by
    rw [i6_post, i5_post]
    exact max_shr_val _ i4_post2 i4_post3
  rw [and_mask_val _ _ _ hm6, i3_post]
  refine ⟨?_, ?_⟩
  · simp [Spec.digestTree, List.slice, i1_post1, i2_post, ← i_post1, i4_post1]
  · rw [← i4_post]; exact Nat.mod_lt _ (by positivity)

@[step]
theorem digest_leaf_spec (p : params.Params) (digest : Slice U8) (hv : (paramsS p).Valid)
    (h : digest.length = p.m.val) :
    slh.digest_leaf p digest ⦃ r => r.val = Spec.digestLeaf (paramsS p) (bytes digest.val) ∧
      r.val < 2 ^ p.hp.val ⦄ := by
  have hm := hv.m_eq
  simp only [paramsS_m] at hm
  have hhp := hv.hp_le
  simp only [paramsS_hp] at hhp
  have hpow : 2 ^ p.hp.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp
  have hpos : 0 < 2 ^ p.hp.val := by positivity
  unfold slh.digest_leaf
  step*
  all_goals try (simp [Slice.length, *]; omega; done)
  subst o_post s_post
  step*
  have h5 : i5.val = 2 ^ p.hp.val := by
    rw [i5_post, Nat.one_shiftLeft]
    apply Nat.mod_eq_of_lt
    simp [U64.size, U64.numBits]; omega
  have hm6 : i6.val = 2 ^ p.hp.val - 1 := by rw [i6_post, h5]
  have h7 : (i4 &&& i6).val = i4.val % 2 ^ p.hp.val := and_mask_val _ _ _ hm6
  have h8 : (i4 &&& i6).val = Spec.digestLeaf (paramsS p) (bytes digest.val) := by
    rw [h7, i4_post]
    simp [Spec.digestLeaf, List.slice, lo_post, i3_post, ← i_post1, ← i1_post1, ← i2_post1,
      h_div_d p hv]
  have h9 : (i4 &&& i6).val < 2 ^ p.hp.val := by rw [h7]; exact Nat.mod_lt _ hpos
  have hmax : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
  obtain ⟨y, hy, hyv⟩ := r_post (by rw [i7_post]; omega)
  rw [hy, result_expect_Ok]
  simp only [WP.spec_ok]
  rw [hyv, i7_post]
  exact ⟨h8, h9⟩

/-- Size of a FORS signature, bounded. -/
theorem fors_len_le {N : Usize} (p : params.Params) (hp : PN p N) :
    p.k.val * (1 + p.a.val) * N.val ≤ 16800 := by
  have hn := hp.le32
  have hk := hp.valid.k_le
  have ha := hp.valid.a_le
  simp only [paramsS_k, paramsS_a] at hk ha
  have h1 : 1 + p.a.val ≤ 15 := by omega
  calc p.k.val * (1 + p.a.val) * N.val ≤ 35 * 15 * 32 :=
        Nat.mul_le_mul (Nat.mul_le_mul hk h1) hn
    _ = 16800 := by norm_num

/-- Size of a hypertree signature, bounded. -/
theorem ht_len_le {N : Usize} (p : params.Params) (hp : PN p N) :
    p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ≤ 53504 := by
  have hn := hp.le32
  have hd := hp.valid.d_le
  have hhp := hp.valid.hp_le
  simp only [paramsS_d, paramsS_hp] at hd hhp
  have h1 : 2 * N.val + 3 + p.hp.val ≤ 76 := by omega
  calc p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ≤ 22 * (76 * 32) :=
        Nat.mul_le_mul hd (Nat.mul_le_mul h1 hn)
    _ = 53504 := by norm_num

theorem forsSigBytes_eq {N : Usize} (p : params.Params) (hp : PN p N) :
    (paramsS p).forsSigBytes = p.k.val * (1 + p.a.val) * N.val := by
  simp [Spec.Params.forsSigBytes, hp.n_eq]

theorem xmssSigBytes_eq {N : Usize} (p : params.Params) (hp : PN p N) :
    (paramsS p).xmssSigBytes = (2 * N.val + 3 + p.hp.val) * N.val := by
  simp [Spec.Params.xmssSigBytes, hp.len, hp.n_eq]

@[step]
theorem with_context_spec (m ctx : Slice U8) (hc : ctx.length ≤ 255)
    (hm : m.length + 257 ≤ Usize.max) :
    slh.with_context m ctx ⦃ r => bytes r.val = Spec.withContext (bytes m.val) (bytes ctx.val) ∧
      r.length = 2 + ctx.length + m.length ⦄ := by
  unfold slh.with_context
  step as ⟨ mp, mp_post ⟩
  rw [try_from_u8_usize_ok _ (by simp [U8.max, U8.numBits]; scalar_tac)]
  simp only [bind_ok, result_expect_Ok]
  have hcv : (UScalar.cast .U8 ctx.len).val = ctx.length :=
    cast_val_of_le .U8 _ (by simp [U8.max, U8.numBits]; scalar_tac)
  step*
  · have : mp2.length = 2 + ctx.length := by
      simp [alloc.vec.Vec.length, mp2_post, mp1_post, mp_post]; scalar_tac
    scalar_tac
  · constructor
    · simp [r_post, mp2_post, mp1_post, mp_post, Spec.withContext, Spec.toByte, List.range,
        List.range.loop]
      apply BitVec.eq_of_toNat_eq
      have : (UScalar.cast .U8 ctx.len).bv.toNat = (UScalar.cast .U8 ctx.len).val := rfl
      simp [this, hcv]
    · simp [alloc.vec.Vec.length, r_post, mp2_post, mp1_post, mp_post]; scalar_tac

theorem setSlice_gen {α} (X Y s : List α) (i : Nat) (hi : i = X.length) (hs : s.length ≤ Y.length) :
    (X ++ Y).setSlice! i s = X ++ s ++ Y.drop s.length := by
  subst hi
  have hm : min s.length (X.length + Y.length - X.length) = s.length := by omega
  have hm2 : min s.length Y.length = s.length := by omega
  simp [List.setSlice!, hm, hm2, List.take_of_length_le, List.drop_append]

/-- Four pieces written over a slice that they fill. -/
theorem setSlice4 {α} (l A L R M : List α) (i j k : Nat) (hi : i = A.length)
    (hj : j = A.length + L.length) (hk : k = A.length + L.length + R.length)
    (hl : l.length = A.length + L.length + R.length + M.length) :
    ((((l.setSlice! 0 A).setSlice! i L).setSlice! j R).setSlice! k M) = A ++ L ++ R ++ M := by
  rw [show l = [] ++ l by simp, setSlice_gen [] l A 0 rfl (by omega), List.nil_append,
    setSlice_gen A _ L i hi (by simp; omega),
    setSlice_gen (A ++ L) _ R j (by simp [hj]) (by simp; omega),
    setSlice_gen (A ++ L ++ R) _ M k (by simp [hk]; omega) (by simp; omega)]
  have : (List.drop M.length (List.drop R.length (List.drop L.length (List.drop A.length l)))) = [] := by
    simp; omega
  rw [this]; simp

theorem setSlice2 {α} (l A L : List α) (i : Nat) (hi : i = A.length)
    (hl : l.length = A.length + L.length) :
    ((l.setSlice! 0 A).setSlice! i L) = A ++ L := by
  rw [show l = [] ++ l by simp, setSlice_gen [] l A 0 rfl (by omega), List.nil_append,
    setSlice_gen A _ L i hi (by simp; omega)]
  have : List.drop L.length (List.drop A.length l) = [] := by simp; omega
  rw [this]; simp

set_option maxHeartbeats 2000000 in
@[step]
theorem sha2_inst_prf_msg_spec {N : Usize} (P : Spec.Params) [hF : Fact (P.family = .sha2)]
    (hPN : P.n = N.val) (hN : NOk N) (sk_prf opt_rand : Array U8 N) (m : Slice U8)
    (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N).prf_msg sk_prf opt_rand m ⦃ r =>
      bytes r.val = Spec.PRFmsg P (bytes sk_prf.val) (bytes opt_rand.val) (bytes m.val) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyFamilySeedN family.Sha2.Insts.SlhdsaFamilyFamilySeedN.prf_msg
  exact prf_msg_spec P hPN hN sk_prf opt_rand m hm

@[step]
theorem sha2_inst_h_msg_spec {N : Usize} (p : params.Params) (hv : (paramsS p).Valid)
    (hPN : p.n = N) (r pk_seed pk_root : Array U8 N) (m : Slice U8)
    (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N).h_msg p r pk_seed pk_root m ⦃ d =>
      bytes d.val = Spec.Hmsg (paramsS p) (bytes r.val) (bytes pk_seed.val) (bytes pk_root.val) (bytes m.val) ∧
      d.length = p.m.val ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyFamilySeedN family.Sha2.Insts.SlhdsaFamilyFamilySeedN.h_msg
  exact h_msg_spec p hv hPN r pk_seed pk_root m hm

@[step]
theorem sha2_inst_fors_sign_spec {N : Usize} (p : params.Params) (hp : PN p N) (md : Slice U8)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk seed) (a : address.Adrs)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N).fors_sign p md sk seed a ⦃ r =>
      bytes r.val = Spec.forsSign (paramsS p) (bytes md.val) (bytes sk.val) (bytes seed.pk_seed.val)
        (adrsS a) ∧
      r.length = p.k.val * (1 + p.a.val) * N.val ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyFamilySeedN family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_sign
  exact fors_sign_spec p hp md sk seed hs a hmd

@[step]
theorem sha2_inst_fors_pk_from_sig_spec {N : Usize} (p : params.Params) (hp : PN p N) (sig md : Slice U8)
    (seed : hash.Seed N) (hs : SeedOk seed) (a : address.Adrs)
    (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val) (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    (family.Sha2.Insts.SlhdsaFamilyFamilySeedN N).fors_pk_from_sig p sig md seed a ⦃ r =>
      bytes r.val = Spec.forsPkFromSig (paramsS p) (bytes sig.val) (bytes md.val) (bytes seed.pk_seed.val)
        (adrsS a) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyFamilySeedN family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_pk_from_sig
  exact fors_pk_from_sig_spec p hp sig md seed hs a hsig hmd

@[step]
theorem sha2_xmss_node_inst_seed_ctx_spec {N : Usize} (hN : NOk N) (pk : Array U8 N) :
    (family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN N).FamilyInst.seed_ctx pk ⦃ s => s.pk_seed = pk ∧ SeedOk s ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyXmssNodeSeedN
  exact sha2_inst_seed_ctx_spec hN pk

@[step]
theorem sha2_ht_ops_seed_ctx_spec {N : Usize} (hN : NOk N) (pk : Array U8 N) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).FamilyInst.seed_ctx pk ⦃ s => s.pk_seed = pk ∧ SeedOk s ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN
  exact sha2_inst_seed_ctx_spec hN pk

@[step]
theorem sha2_ht_ops_prf_msg_spec {N : Usize} (P : Spec.Params) [hF : Fact (P.family = .sha2)]
    (hPN : P.n = N.val) (hN : NOk N) (sk_prf opt_rand : Array U8 N) (m : Slice U8)
    (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).FamilyInst.prf_msg sk_prf opt_rand m ⦃ r =>
      bytes r.val = Spec.PRFmsg P (bytes sk_prf.val) (bytes opt_rand.val) (bytes m.val) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN
  exact sha2_inst_prf_msg_spec P hPN hN sk_prf opt_rand m hm

@[step]
theorem sha2_ht_ops_h_msg_spec {N : Usize} (p : params.Params) (hv : (paramsS p).Valid)
    (hPN : p.n = N) (r pk_seed pk_root : Array U8 N) (m : Slice U8)
    (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).FamilyInst.h_msg p r pk_seed pk_root m ⦃ d =>
      bytes d.val = Spec.Hmsg (paramsS p) (bytes r.val) (bytes pk_seed.val) (bytes pk_root.val) (bytes m.val) ∧
      d.length = p.m.val ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN
  exact sha2_inst_h_msg_spec p hv hPN r pk_seed pk_root m hm

@[step]
theorem sha2_ht_ops_fors_sign_spec {N : Usize} (p : params.Params) (hp : PN p N) (md : Slice U8)
    (sk : Array U8 N) (seed : hash.Seed N) (hs : SeedOk seed) (a : address.Adrs)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).FamilyInst.fors_sign p md sk seed a ⦃ r =>
      bytes r.val = Spec.forsSign (paramsS p) (bytes md.val) (bytes sk.val) (bytes seed.pk_seed.val)
        (adrsS a) ∧
      r.length = p.k.val * (1 + p.a.val) * N.val ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN
  exact sha2_inst_fors_sign_spec p hp md sk seed hs a hmd

@[step]
theorem sha2_ht_ops_fors_pk_from_sig_spec {N : Usize} (p : params.Params) (hp : PN p N) (sig md : Slice U8)
    (seed : hash.Seed N) (hs : SeedOk seed) (a : address.Adrs)
    (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val) (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).FamilyInst.fors_pk_from_sig p sig md seed a ⦃ r =>
      bytes r.val = Spec.forsPkFromSig (paramsS p) (bytes sig.val) (bytes md.val) (bytes seed.pk_seed.val)
        (adrsS a) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN
  exact sha2_inst_fors_pk_from_sig_spec p hp sig md seed hs a hsig hmd

@[step]
theorem sha2_inst_ht_sign_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sk : Array U8 N)
    (seed : hash.Seed N) (hs : SeedOk seed) (idx_tree : U64) (idx_leaf : U32)
    (hl : idx_leaf.val < 2 ^ p.hp.val) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).ht_sign p m sk seed idx_tree idx_leaf ⦃ r =>
      bytes r.val = Spec.htSign (paramsS p) (bytes m.val) (bytes sk.val) (bytes seed.pk_seed.val)
        idx_tree.val idx_leaf.val ∧
      r.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_sign
  exact ht_sign_spec p hp m sk seed hs idx_tree idx_leaf hl

@[step]
theorem sha2_inst_ht_verify_spec {N : Usize} (p : params.Params) (hp : PN p N) (m : Array U8 N) (sig : Slice U8)
    (seed : hash.Seed N) (hs : SeedOk seed) (idx_tree : U64) (idx_leaf : U32) (pk_root : Array U8 N)
    (h : sig.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val))
    (hl : idx_leaf.val < 2 ^ p.hp.val) :
    (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N).ht_verify p m sig seed idx_tree idx_leaf pk_root ⦃ b =>
      b = Spec.htVerify (paramsS p) (bytes m.val) (bytes sig.val) (bytes seed.pk_seed.val) idx_tree.val
        idx_leaf.val (bytes pk_root.val) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_verify
  exact ht_verify_spec p hp m sig seed hs idx_tree idx_leaf pk_root h hl

@[step]
theorem slh_keygen_internal_spec {N : Usize} (p : params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed : Array U8 N) (sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    slh.slh_keygen_internal p sk_seed sk_prf pk_seed sk pk ⦃ r =>
      (bytes r.1.val, bytes r.2.val) =
        Spec.slhKeygenInternal (paramsS p) (bytes sk_seed.val) (bytes sk_prf.val)
          (bytes pk_seed.val) ∧
      r.1.length = 4 * N.val ∧ r.2.length = 2 * N.val ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hd := hv.d_ge
  simp only [paramsS_d] at hd
  unfold slh.slh_keygen_internal slh.slh_keygen_internal_with
  let* ⟨ a, a_post ⟩ ← adrs_new_spec
  step as ⟨ o_d, r_d, ho_d, hr_d ⟩
  step as ⟨ i, i_post_eq ⟩
  have i_post : i.val = p.d.val - 1 := by rw [i_post_eq, hr_d]
  let* ⟨ adrs, adrs_post ⟩ ← with_layer_spec
  let* ⟨ seed, seed_pk, seed_ok ⟩ ← sha2_xmss_node_inst_seed_ctx_spec hp.nok
  let* ⟨ pk_root, pk_root_post ⟩ ← sha2_inst_xmss_node_spec p hp sk_seed 0#u32 p.hp seed seed_ok adrs
    (by simp)
  let* ⟨ sk1, sk1_post, sk1_len ⟩ ← set_block_spec
  let* ⟨ sk2, sk2_post, sk2_len ⟩ ← set_block_spec
  let* ⟨ sk3, sk3_post, sk3_len ⟩ ← set_block_spec
  let* ⟨ sk4, sk4_post, sk4_len ⟩ ← set_block_spec
  let* ⟨ pk1, pk1_post, pk1_len ⟩ ← set_block_spec
  let* ⟨ pk2, pk2_post, pk2_len ⟩ ← set_block_spec
  have hl1 : sk_seed.val.length = N.val := by simp
  have hl2 : sk_prf.val.length = N.val := by simp
  have hl3 : pk_seed.val.length = N.val := by simp
  have hl4 : pk_root.val.length = N.val := by simp
  have hsk4 : sk4.val = sk_seed.val ++ sk_prf.val ++ pk_seed.val ++ pk_root.val := by
    rw [sk4_post, sk3_post, sk2_post, sk1_post]
    have hsk' : sk.val.length = 4 * N.val := hsk
    simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl,
      show (2#usize).val = 2 from rfl, show (3#usize).val = 3 from rfl, Nat.zero_mul]
    refine setSlice4 _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
    · rw [hl1]; ring
    · rw [hl1, hl2]; ring
    · rw [hl1, hl2, hl3]; ring
    · rw [hl1, hl2, hl3, hl4, hsk']; ring
  have hpk2 : pk2.val = pk_seed.val ++ pk_root.val := by
    rw [pk2_post, pk1_post]
    have hpk' : pk.val.length = 2 * N.val := hpk
    simp only [show (0#usize).val = 0 from rfl, show (1#usize).val = 1 from rfl, Nat.zero_mul]
    refine setSlice2 _ _ _ _ ?_ ?_
    · rw [hl3]; ring
    · rw [hl3, hl4, hpk']; ring
  have ha : adrsS adrs = { Spec.Adrs.zero with layer := p.d.val - 1 } := by
    simp [adrsS, adrs_post, a_post, Spec.Adrs.zero, i_post]
  refine ⟨?_, ?_, ?_⟩
  · simp [Spec.slhKeygenInternal, hsk4, hpk2, pk_root_post, ha, seed_pk]
  · rw [sk4_len, sk3_len, sk2_len, sk1_len, hsk]
  · rw [pk2_len, pk1_len, hpk]

theorem bytes_block_N {N : Usize} (p : params.Params) (hp : PN p N) (s : Slice U8) (r : Array U8 N)
    (i : Nat) (h : r.val = (s.val.drop (i * N.val)).take N.val) :
    bytes r.val = Spec.block (paramsS p) (bytes s.val) i :=
  bytes_block (paramsS p) s.val r.val i (by rw [h, hp.n])

set_option maxHeartbeats 2000000 in
@[step]
theorem slh_sign_internal_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val)) :
    slh.slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (paramsS p) (bytes m.val) (bytes sk.val)
        (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hmq := hv.m_eq
  simp only [paramsS_m] at hmq
  have hfl := fors_len_le p hp
  have hhl := ht_len_le p hp
  unfold slh.slh_sign_internal slh.slh_sign_internal_with
  let* ⟨ sk_seed, sk_seed_post ⟩ ← block_spec
  let* ⟨ sk_prf, sk_prf_post ⟩ ← block_spec
  let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
  let* ⟨ pk_root, pk_root_post ⟩ ← block_spec
  let* ⟨ r, r_post ⟩ ← sha2_ht_ops_prf_msg_spec (paramsS p) hp.n hp.nok
  let* ⟨ digest, digest_post, digest_len ⟩ ← sha2_ht_ops_h_msg_spec p hv hp.n_eq
  let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
  let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
  let* ⟨ a, a_post ⟩ ← adrs_new_spec
  let* ⟨ a1, a1_post ⟩ ← with_tree_spec
  let* ⟨ a2, a2_post, a2_post1 ⟩ ← with_type_spec
  let* ⟨ adrs, adrs_post ⟩ ← with_keypair_spec
  let* ⟨ seed, seed_pk, seed_ok ⟩ ← sha2_ht_ops_seed_ctx_spec hp.nok
  let* ⟨ i, i_post, i_post1 ⟩ ← md_bytes_spec
  let* ⟨ md, md_post, md_len ⟩ ← alloc.vec.Vec.index_Range_spec
  let* ⟨ sig_fors, sig_fors_post, sig_fors_len ⟩ ← sha2_ht_ops_fors_sign_spec p hp md sk_seed seed seed_ok adrs
  let* ⟨ pk_fors, pk_fors_post ⟩ ← sha2_ht_ops_fors_pk_from_sig_spec p hp (alloc.vec.Vec.deref sig_fors) md seed
    seed_ok adrs
  let* ⟨ sig_ht, sig_ht_post, sig_ht_len ⟩ ← sha2_inst_ht_sign_spec p hp pk_fors sk_seed seed seed_ok idx_tree
    idx_leaf idx_leaf_lt
  let* ⟨ s3, s3_post ⟩ ← Array.to_slice.step_spec
  let* ⟨ sg0, sg0_post ⟩ ← extend_spec
  have hl0 : sg0.length = N.val := by
    simp only [alloc.vec.Vec.length]; rw [sg0_post, s3_post]; simp
  let* ⟨ sg1, sg1_post ⟩ ← extend_spec
  have hl1 : sg1.length = N.val + p.k.val * (1 + p.a.val) * N.val := by
    have : sg1.val.length = sg0.val.length + sig_fors.val.length := by rw [sg1_post]; simp
    simp only [alloc.vec.Vec.length] at hl0 sig_fors_len ⊢; omega
  let* ⟨ sg2, sg2_post ⟩ ← extend_spec
  have hb0 := bytes_block_N p hp sk sk_seed 0 sk_seed_post
  have hb1 := bytes_block_N p hp sk sk_prf 1 sk_prf_post
  have hb2 := bytes_block_N p hp sk pk_seed 2 pk_seed_post
  have hb3 := bytes_block_N p hp sk pk_root 3 pk_root_post
  have hadrs : adrsS adrs = { { Spec.Adrs.zero with tree := idx_tree.val }.setTypeAndClear
      Spec.FORS_TREE with keypair := idx_leaf.val } := by
    simp [adrsS, adrs_post, a2_post1, a1_post, a_post, Spec.Adrs.setTypeAndClear,
      Spec.Adrs.zero, Spec.FORS_TREE, global_simps]
  have hmd : bytes md.val = (bytes digest.val).take (paramsS p).mdBytes := by
    simp [md_post, List.slice, i_post1]
  have hsig : bytes sg2.val = bytes r.val ++ bytes sig_fors.val ++ bytes sig_ht.val := by
    simp [sg2_post, sg1_post, sg0_post, s3_post]
  simp only [vec_deref_val] at *
  rw [seed_pk] at sig_fors_post pk_fors_post sig_ht_post
  constructor
  · simp only [Spec.slhSignInternal]
    rw [← hb0, ← hb1, ← hb2, ← hb3, ← r_post, ← digest_post, ← hmd, ← idx_tree_post,
      ← idx_leaf_post, ← hadrs, ← sig_fors_post, ← pk_fors_post, ← sig_ht_post, hsig]
  · rw [sigBytes_eq p hv, forsSigBytes_eq p hp, xmssSigBytes_eq p hp]
    have : sg2.val.length = sg1.val.length + sig_ht.val.length := by rw [sg2_post]; simp
    simp only [alloc.vec.Vec.length] at hl1 sig_ht_len ⊢
    simp only [paramsS_n, paramsS_d, hp.n_eq]
    omega

set_option maxHeartbeats 2000000 in
/-- For every byte string `sig`, of any length. -/
@[step]
theorem slh_verify_internal_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val)) :
    slh.slh_verify_internal N p m sig pk ⦃ b =>
      b = Spec.slhVerifyInternal (paramsS p) (bytes m.val) (bytes sig.val) (bytes pk.val) ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hmq := hv.m_eq
  simp only [paramsS_m] at hmq
  have hfl := fors_len_le p hp
  have hhl := ht_len_le p hp
  have hfe := forsSigBytes_eq p hp
  have hxe := xmssSigBytes_eq p hp
  unfold slh.slh_verify_internal slh.slh_verify_internal_with
  let* ⟨ sig_bytes, sig_bytes_post, sig_bytes_post1 ⟩ ← sig_bytes_spec
  split
  · rename_i hlen
    have : sig.val.length ≠ (paramsS p).sigBytes := by
      simp only [bne_iff_ne, ne_eq] at hlen
      intro h; apply hlen; scalar_tac
    simp [Spec.slhVerifyInternal, this]
  · rename_i hlen
    have hlen' : sig.val.length = (paramsS p).sigBytes := by
      simp at hlen; scalar_tac
    have hsb : (paramsS p).sigBytes = N.val + p.k.val * (1 + p.a.val) * N.val +
        p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) := by
      rw [sigBytes_eq p hv, hfe, hxe]; simp [hp.n_eq]
    let* ⟨ i1, i1_post, i1_post1 ⟩ ← fors_sig_bytes_spec
    let* ⟨ fors_end, fors_end_post ⟩ ← Usize.add_spec
    let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
    let* ⟨ pk_root, pk_root_post ⟩ ← block_spec
    let* ⟨ r, r_post ⟩ ← block_spec
    let* ⟨ digest, digest_post, digest_len ⟩ ← sha2_ht_ops_h_msg_spec p hv hp.n_eq
    let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
    let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
    let* ⟨ a, a_post ⟩ ← adrs_new_spec
    let* ⟨ a1, a1_post ⟩ ← with_tree_spec
    let* ⟨ a2, a2_post, a2_post1 ⟩ ← with_type_spec
    let* ⟨ adrs, adrs_post ⟩ ← with_keypair_spec
    let* ⟨ seed, seed_pk, seed_ok ⟩ ← sha2_ht_ops_seed_ctx_spec hp.nok
    let* ⟨ s2, s2_post, s2_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ i2, i2_post, i2_post1 ⟩ ← md_bytes_spec
    let* ⟨ s3, s3_post, s3_len ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ pk_fors, pk_fors_post ⟩ ← sha2_ht_ops_fors_pk_from_sig_spec p hp s2 s3 seed seed_ok adrs
      (by rw [s2_len, fors_end_post, i1_post, hp.n_eq]; omega) (by rw [s3_len, i2_post]; omega)
    let* ⟨ s4, s4_post, s4_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ b, b_post ⟩ ← sha2_inst_ht_verify_spec p hp pk_fors s4 seed seed_ok idx_tree idx_leaf pk_root
      (by rw [s4_len, sig_bytes_post1, fors_end_post, i1_post, hfe, hxe]; simp only [hp.n_eq]; omega)
      idx_leaf_lt
    have hb0 := bytes_block_N p hp pk pk_seed 0 pk_seed_post
    have hb1 := bytes_block_N p hp pk pk_root 1 pk_root_post
    have hadrs : adrsS adrs = { { Spec.Adrs.zero with tree := idx_tree.val }.setTypeAndClear
        Spec.FORS_TREE with keypair := idx_leaf.val } := by
      simp [adrsS, adrs_post, a2_post1, a1_post, a_post, Spec.Adrs.setTypeAndClear,
        Spec.Adrs.zero, Spec.FORS_TREE, global_simps]
    have hmd : bytes s3.val = (bytes digest.val).take (paramsS p).mdBytes := by
      simp [s3_post, List.slice, i2_post1]
    have h5 : bytes s2.val =
        ((bytes sig.val).drop (paramsS p).n).take (paramsS p).forsSigBytes := by
      simp [s2_post, List.slice, fors_end_post, i1_post1, hp.n_eq]
    have h9 : bytes s4.val = (bytes sig.val).drop ((paramsS p).n + (paramsS p).forsSigBytes) := by
      rw [s4_post]
      simp only [List.slice]
      rw [List.take_of_length_le (by simp only [List.length_drop, sig_bytes_post1]; omega)]
      simp [fors_end_post, i1_post1, hp.n_eq]
    have hr : bytes r.val = (bytes sig.val).take (paramsS p).n := by
      simp [r_post, hp.n_eq]
    rw [seed_pk] at pk_fors_post b_post
    simp only [vec_deref_val] at *
    simp only [Spec.slhVerifyInternal]
    rw [if_neg (by simp [hlen']), ← hb0, ← hb1, ← hr, ← digest_post, ← hmd, ← idx_tree_post,
      ← idx_leaf_post, ← hadrs, ← h5, ← pk_fors_post, ← h9, ← b_post]

theorem room_ctx (m : Slice U8) (n : Nat) (L : Nat) (hm : Room m.length (msgSlack n + 257))
    (hL : L ≤ 257 + m.length) : Room L (msgSlack n) := by
  simp only [Room] at *; omega

@[step]
theorem sha2_inst_slh_keygen_internal_spec {N : Usize} (p : params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed : Array U8 N) (sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    (family.Sha2.Insts.SlhdsaFamilySlhInternalOps N).slh_keygen_internal p sk_seed sk_prf pk_seed sk pk ⦃ r =>
      (bytes r.1.val, bytes r.2.val) =
        Spec.slhKeygenInternal (paramsS p) (bytes sk_seed.val) (bytes sk_prf.val) (bytes pk_seed.val) ∧
      r.1.length = 4 * N.val ∧ r.2.length = 2 * N.val ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilySlhInternalOps family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_keygen_internal
  exact slh_keygen_internal_spec p hp sk_seed sk_prf pk_seed sk pk hsk hpk

@[step]
theorem sha2_inst_slh_sign_internal_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilySlhInternalOps N).slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (paramsS p) (bytes m.val) (bytes sk.val) (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilySlhInternalOps family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_sign_internal
  exact slh_sign_internal_spec p hp m sk addrnd hsk hm

@[step]
theorem sha2_inst_slh_verify_internal_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val)) :
    (family.Sha2.Insts.SlhdsaFamilySlhInternalOps N).slh_verify_internal p m sig pk ⦃ b =>
      b = Spec.slhVerifyInternal (paramsS p) (bytes m.val) (bytes sig.val) (bytes pk.val) ⦄ := by
  unfold family.Sha2.Insts.SlhdsaFamilySlhInternalOps family.Sha2.Insts.SlhdsaFamilySlhInternalOps.slh_verify_internal
  exact slh_verify_internal_spec p hp m sig pk hpk hm

@[step]
theorem slh_sign_spec {N : Usize} (p : params.Params) (hp : PN p N) (m ctx sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    slh.slh_sign p m ctx sk addrnd ⦃ r =>
      r.map (fun v => bytes v.val) =
        Spec.slhSign (paramsS p) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes addrnd.val) ⦄ := by
  unfold slh.slh_sign slh.slh_sign_with
  by_cases hc : ctx.len > 255#usize
  · have : ctx.val.length > 255 := by scalar_tac
    simp [hc, Spec.slhSign, this]
  · have hc' : ctx.length ≤ 255 := by scalar_tac
    have hc'' : ¬ ctx.val.length > 255 := by scalar_tac
    simp only [hc, ite_false]
    have hR := hm
    simp only [Room] at hR
    let* ⟨ mp, mp_post, mp_len ⟩ ← with_context_spec
    let* ⟨ v, v_post, v_len ⟩ ← sha2_inst_slh_sign_internal_spec p hp (alloc.vec.Vec.deref mp) sk addrnd hsk
      (room_ctx m N.val _ hm (by simp [mp_len]; omega))
    simp [Spec.slhSign, hc'', v_post, mp_post]

@[step]
theorem slh_verify_spec {N : Usize} (p : params.Params) (hp : PN p N) (m sig ctx pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    slh.slh_verify N p m sig ctx pk ⦃ b =>
      b = Spec.slhVerify (paramsS p) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄ := by
  unfold slh.slh_verify slh.slh_verify_with
  by_cases hc : ctx.len > 255#usize
  · have : ctx.val.length > 255 := by scalar_tac
    simp [hc, Spec.slhVerify, this]
  · have hc' : ctx.length ≤ 255 := by scalar_tac
    have hc'' : ¬ ctx.val.length > 255 := by scalar_tac
    simp only [hc, ite_false]
    have hv := hp.valid
    let* ⟨ sig_bytes, sig_bytes_post, sig_bytes_post1 ⟩ ← sig_bytes_spec
    split
    · rename_i hlen
      have : sig.val.length ≠ (paramsS p).sigBytes := by
        simp only [bne_iff_ne, ne_eq] at hlen
        intro h; apply hlen; scalar_tac
      simp [Spec.slhVerify, Spec.slhVerifyInternal, hc'', this]
    · have hR := hm
      simp only [Room] at hR
      let* ⟨ mp, mp_post, mp_len ⟩ ← with_context_spec
      let* ⟨ b, b_post ⟩ ← sha2_inst_slh_verify_internal_spec p hp (alloc.vec.Vec.deref mp) sig pk hpk
        (room_ctx m N.val _ hm (by simp [mp_len]; omega))
      simp [Spec.slhVerify, hc'', b_post, mp_post]


/-- A signature of the wrong length is rejected before the message is read: the result is the
same for every message, of any length. -/
theorem slh_verify_rejects_signature_length {N : Usize} (p : params.Params) (hp : PN p N)
    (m sig ctx pk : Slice U8) (hs : sig.length ≠ (paramsS p).sigBytes) :
    slh.slh_verify N p m sig ctx pk = ok false := by
  unfold slh.slh_verify slh.slh_verify_with
  obtain ⟨n, hn, hn_eq, _⟩ := spec_imp_exists (sig_bytes_spec p hp.valid)
  by_cases hc : ctx.len > 255#usize
  · simp [hc]
  · simp only [hc, hn, ite_false, bind_ok]
    simp
    intro h
    exact absurd (h.trans hn_eq) (by simpa [Slice.length] using hs)

end slhdsa
