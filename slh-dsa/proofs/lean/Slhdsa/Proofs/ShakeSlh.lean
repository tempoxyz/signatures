import Slhdsa.Proofs.Slh
import Slhdsa.Proofs.ShakeHt
import Slhdsa.Proofs.ShakeFors
open Aeneas Aeneas.Std Result
namespace slhdsa.Shake

private theorem n_shape (p : _root_.slhdsa.params.Params) : (params p).n = (paramsS p).n := rfl
private theorem mdBytes_shape (p : _root_.slhdsa.params.Params) : (params p).mdBytes = (paramsS p).mdBytes := rfl
private theorem sigBytes_shape (p : _root_.slhdsa.params.Params) : (params p).sigBytes = (paramsS p).sigBytes := rfl
private theorem forsSigBytes_shape (p : _root_.slhdsa.params.Params) : (params p).forsSigBytes = (paramsS p).forsSigBytes := rfl
private theorem xmssSigBytes_shape (p : _root_.slhdsa.params.Params) : (params p).xmssSigBytes = (paramsS p).xmssSigBytes := rfl
private theorem block_shape (p : _root_.slhdsa.params.Params) : Spec.block (params p) = Spec.block (paramsS p) := rfl
private theorem digestTree_shape (p : _root_.slhdsa.params.Params) : Spec.digestTree (params p) = Spec.digestTree (paramsS p) := rfl
private theorem digestLeaf_shape (p : _root_.slhdsa.params.Params) : Spec.digestLeaf (params p) = Spec.digestLeaf (paramsS p) := rfl

theorem prf_msg_params {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (key opt : Array U8 N) (m : Slice U8) :
    shake.hash.prf_msg key opt m ⦃ r => bytes r.val =
      Spec.PRFmsg (params p) (bytes key.val) (bytes opt.val) (bytes m.val) ⦄ := by
  simpa only [params, Spec.PRFmsg, paramsS_n, hp.n_eq] using prf_msg_spec key opt m

theorem h_msg_params {N : Usize} (p : _root_.slhdsa.params.Params) (r pk root : Array U8 N) (m : Slice U8) :
    shake.hash.h_msg p r pk root m ⦃ d => bytes d.val =
      Spec.Hmsg (params p) (bytes r.val) (bytes pk.val) (bytes root.val) (bytes m.val) ∧ d.length = p.m.val ⦄ := by
  apply WP.spec_mono (h_msg_spec p r pk root m)
  intro d hd
  exact ⟨hd, by simpa [alloc.vec.Vec.length] using congrArg List.length hd⟩

@[step]
theorem shake_inst_prf_msg_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (key opt : Array U8 N) (m : Slice U8) :
    (family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN N).prf_msg key opt m ⦃ r => bytes r.val =
      Spec.PRFmsg (params p) (bytes key.val) (bytes opt.val) (bytes m.val) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN.prf_msg
  exact prf_msg_params p hp key opt m

@[step]
theorem shake_inst_h_msg_spec {N : Usize} (p : _root_.slhdsa.params.Params) (r pk root : Array U8 N) (m : Slice U8) :
    (family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN N).h_msg p r pk root m ⦃ d => bytes d.val =
      Spec.Hmsg (params p) (bytes r.val) (bytes pk.val) (bytes root.val) (bytes m.val) ∧ d.length = p.m.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN.h_msg
  exact h_msg_params p r pk root m

@[step]
theorem shake_inst_fors_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (len : md.length = (p.k.val * p.a.val + 7) / 8)
    (domain : a.typ = address.FORS_TREE ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    (family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN N).fors_sign p md sk seed a ⦃ r =>
      bytes r.val = Spec.forsSign (params p) (bytes md.val) (bytes sk.val) (bytes seed.val) (adrsS a) ∧
      r.length = p.k.val * (1 + p.a.val) * N.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN.fors_sign
  exact fors_sign_spec p hp md sk seed a len

@[step]
theorem shake_inst_fors_pk_from_sig_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sig md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (len : sig.length = p.k.val * (1 + p.a.val) * N.val) (mdLen : md.length = (p.k.val * p.a.val + 7) / 8)
    (domain : a.typ = address.FORS_TREE ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    (family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN N).fors_pk_from_sig p sig md seed a ⦃ out =>
      bytes out.val = Spec.forsPkFromSig (Shake.params p) (bytes sig.val) (bytes md.val) (bytes seed.val) (adrsS a) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN family.Shake.Insts.SlhdsaFamilyFamilyArrayU8NN.fors_pk_from_sig
  exact fors_pk_from_sig_spec p hp sig md seed a len mdLen

@[step]
theorem shake_xmss_node_inst_seed_ctx_spec {N : Usize} (pk : Array U8 N) :
    (family.Shake.Insts.SlhdsaFamilyXmssNodeArrayU8NN N).FamilyInst.seed_ctx pk ⦃ s => s = pk ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyXmssNodeArrayU8NN
  exact shake_inst_seed_ctx_spec pk

@[step]
theorem shake_ht_ops_seed_ctx_spec {N : Usize} (pk : Array U8 N) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).FamilyInst.seed_ctx pk ⦃ s => s = pk ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN
  exact shake_inst_seed_ctx_spec pk

@[step]
theorem shake_ht_ops_prf_msg_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (key opt : Array U8 N) (m : Slice U8) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).FamilyInst.prf_msg key opt m ⦃ r => bytes r.val =
      Spec.PRFmsg (params p) (bytes key.val) (bytes opt.val) (bytes m.val) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN
  exact shake_inst_prf_msg_spec p hp key opt m

@[step]
theorem shake_ht_ops_h_msg_spec {N : Usize} (p : _root_.slhdsa.params.Params) (r pk root : Array U8 N) (m : Slice U8) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).FamilyInst.h_msg p r pk root m ⦃ d => bytes d.val =
      Spec.Hmsg (params p) (bytes r.val) (bytes pk.val) (bytes root.val) (bytes m.val) ∧ d.length = p.m.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN
  exact shake_inst_h_msg_spec p r pk root m

@[step]
theorem shake_ht_ops_fors_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (len : md.length = (p.k.val * p.a.val + 7) / 8)
    (domain : a.typ = address.FORS_TREE ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).FamilyInst.fors_sign p md sk seed a ⦃ r =>
      bytes r.val = Spec.forsSign (params p) (bytes md.val) (bytes sk.val) (bytes seed.val) (adrsS a) ∧
      r.length = p.k.val * (1 + p.a.val) * N.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN
  exact shake_inst_fors_sign_spec p hp md sk seed a len domain

@[step]
theorem shake_ht_ops_fors_pk_from_sig_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sig md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (len : sig.length = p.k.val * (1 + p.a.val) * N.val) (mdLen : md.length = (p.k.val * p.a.val + 7) / 8)
    (domain : a.typ = address.FORS_TREE ∧ a.word2 = 0#u32 ∧ a.word3 = 0#u32) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).FamilyInst.fors_pk_from_sig p sig md seed a ⦃ out =>
      bytes out.val = Spec.forsPkFromSig (Shake.params p) (bytes sig.val) (bytes md.val) (bytes seed.val) (adrsS a) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN
  exact shake_inst_fors_pk_from_sig_spec p hp sig md seed a len mdLen domain

@[step]
theorem shake_inst_ht_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk seed : Array U8 N)
    (idx_tree : U64) (idx_leaf : U32) (hl : idx_leaf.val < 2 ^ p.hp.val) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).ht_sign p m sk seed idx_tree idx_leaf ⦃ r =>
      bytes r.val = Spec.htSign (params p) (bytes m.val) (bytes sk.val) (bytes seed.val)
        idx_tree.val idx_leaf.val ∧
      r.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN.ht_sign
  exact ht_sign_spec p hp m sk seed idx_tree idx_leaf hl

@[step]
theorem shake_inst_ht_verify_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m : Array U8 N) (sig : Slice U8)
    (seed : Array U8 N) (idx_tree : U64) (idx_leaf : U32) (pk_root : Array U8 N)
    (h : sig.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val))
    (hl : idx_leaf.val < 2 ^ p.hp.val) :
    (family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN N).ht_verify p m sig seed idx_tree idx_leaf pk_root ⦃ b =>
      b = Spec.htVerify (params p) (bytes m.val) (bytes sig.val) (bytes seed.val) idx_tree.val
        idx_leaf.val (bytes pk_root.val) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN family.Shake.Insts.SlhdsaFamilyHtOpsArrayU8NN.ht_verify
  exact ht_verify_spec p hp m sig seed idx_tree idx_leaf pk_root h hl

@[step]
theorem slh_keygen_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed : Array U8 N) (sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    shake.slh.slh_keygen_internal p sk_seed sk_prf pk_seed sk pk ⦃ r =>
      (bytes r.1.val, bytes r.2.val) =
        Spec.slhKeygenInternal (params p) (bytes sk_seed.val) (bytes sk_prf.val)
          (bytes pk_seed.val) ∧
      r.1.length = 4 * N.val ∧ r.2.length = 2 * N.val ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hd := hv.d_ge
  simp only [paramsS_d] at hd
  have hhp := hv.hp_le
  simp only [paramsS_hp] at hhp
  have hpow : (0 + 1) * 2 ^ p.hp.val ≤ 2 ^ 32 := by
    have : 2 ^ p.hp.val ≤ 2 ^ 9 := Nat.pow_le_pow_right (by decide) hhp
    omega
  unfold shake.slh.slh_keygen_internal slh.slh_keygen_internal_with
  let* ⟨ a, a_post ⟩ ← adrs_new_spec
  step as ⟨ o_d, r_d, ho_d, hr_d ⟩
  step as ⟨ i, i_post_eq ⟩
  have i_post : i.val = p.d.val - 1 := by rw [i_post_eq, hr_d]
  let* ⟨ adrs, adrs_post ⟩ ← with_layer_spec
  let* ⟨ seed, seed_eq ⟩ ← shake_xmss_node_inst_seed_ctx_spec pk_seed
  subst seed
  let* ⟨ pk_root, pk_root_post ⟩ ← shake_inst_xmss_node_spec p hp sk_seed 0#u32 p.hp pk_seed adrs
    (by simpa using hpow)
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
  · simp [Spec.slhKeygenInternal, hsk4, hpk2, pk_root_post, ha, show (params p).hp = p.hp.val from rfl, show (params p).d = p.d.val from rfl]
  · rw [sk4_len, sk3_len, sk2_len, sk1_len, hsk]
  · rw [pk2_len, pk1_len, hpk]

/-- A public signer normalizes its FORS address before generating the signature. -/
theorem fors_sign_domain {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (md : Slice U8) (sk seed : Array U8 N) (a : address.Adrs)
    (len : md.length=(p.k.val*p.a.val+7)/8)
    (_domain : a.typ=address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32) :
    shake.fors.fors_sign p md sk seed a ⦃ r => bytes r.val=Spec.forsSign (params p)
      (bytes md.val) (bytes sk.val) (bytes seed.val) (adrsS a) ∧ r.length=p.k.val*(1+p.a.val)*N.val ⦄ :=
  fors_sign_spec p hp md sk seed a len

/-- The verifier constructs a cleared FORS_TREE address before recovering the FORS key.
    Native recovery implementations can rely on these three caller-established fields. -/
theorem fors_verify_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sig md : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (len : sig.length=p.k.val*(1+p.a.val)*N.val) (mdLen : md.length=(p.k.val*p.a.val+7)/8)
    (_domain : a.typ=address.FORS_TREE ∧ a.word2=0#u32 ∧ a.word3=0#u32) :
    shake.fors.fors_pk_from_sig p sig md seed a ⦃ out =>
      bytes out.val=Spec.forsPkFromSig (Shake.params p) (bytes sig.val) (bytes md.val) (bytes seed.val) (adrsS a) ⦄ :=
  fors_pk_from_sig_spec p hp sig md seed a len mdLen

set_option maxHeartbeats 2000000 in
theorem slh_sign_internal_all_lengths {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) :
    shake.slh.slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (params p) (bytes m.val) (bytes sk.val)
        (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hmq := hv.m_eq
  simp only [paramsS_m] at hmq
  have hfl := fors_len_le p hp
  have hhl := ht_len_le p hp
  unfold shake.slh.slh_sign_internal slh.slh_sign_internal_with
  let* ⟨ sk_seed, sk_seed_post ⟩ ← block_spec
  let* ⟨ sk_prf, sk_prf_post ⟩ ← block_spec
  let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
  let* ⟨ pk_root, pk_root_post ⟩ ← block_spec
  let* ⟨ r, r_post ⟩ ← shake_ht_ops_prf_msg_spec p hp
  let* ⟨ digest, digest_post, digest_len ⟩ ← shake_ht_ops_h_msg_spec p
  let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
  let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
  let* ⟨ a, a_post ⟩ ← adrs_new_spec
  let* ⟨ a1, a1_post ⟩ ← with_tree_spec
  let* ⟨ a2, a2_post, a2_post1 ⟩ ← with_type_spec
  let* ⟨ adrs, adrs_post ⟩ ← with_keypair_spec
  let* ⟨ seed, seed_eq ⟩ ← shake_ht_ops_seed_ctx_spec pk_seed
  subst seed
  let* ⟨ i, i_post, i_post1 ⟩ ← md_bytes_spec
  let* ⟨ md, md_post, md_len ⟩ ← alloc.vec.Vec.index_Range_spec
  have domain : adrs.typ=address.FORS_TREE ∧ adrs.word2=0#u32 ∧ adrs.word3=0#u32 := by simp [adrs_post,a2_post1]
  have mdSize : md.length=(p.k.val*p.a.val+7)/8 := by rw [md_len,i_post]; omega
  let* ⟨ sig_fors, sig_fors_post, sig_fors_len ⟩ ← shake_ht_ops_fors_sign_spec p hp md sk_seed pk_seed adrs mdSize domain
  let* ⟨ pk_fors, pk_fors_post ⟩ ← shake_ht_ops_fors_pk_from_sig_spec p hp (alloc.vec.Vec.deref sig_fors) md pk_seed adrs
    (by simpa only [vec_deref_length] using sig_fors_len) mdSize domain
  let* ⟨ sig_ht, sig_ht_post, sig_ht_len ⟩ ← shake_inst_ht_sign_spec p hp pk_fors sk_seed pk_seed idx_tree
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
  constructor
  · simp only [Spec.slhSignInternal, block_shape, digestLeaf_shape, digestTree_shape, mdBytes_shape, sigBytes_shape, forsSigBytes_shape, xmssSigBytes_shape, n_shape]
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
theorem slh_sign_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val)) :
    shake.slh.slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (params p) (bytes m.val) (bytes sk.val)
        (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := slh_sign_internal_all_lengths p hp m sk addrnd hsk

theorem slh_verify_internal_all_lengths {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hpk : pk.length = 2 * N.val) :
    shake.slh.slh_verify_internal N p m sig pk ⦃ b =>
      b = Spec.slhVerifyInternal (params p) (bytes m.val) (bytes sig.val) (bytes pk.val) ⦄ := by
  have hv := hp.valid
  have hn := hp.le32
  have hmq := hv.m_eq
  simp only [paramsS_m] at hmq
  have hfl := fors_len_le p hp
  have hhl := ht_len_le p hp
  have hfe := forsSigBytes_eq p hp
  have hxe := xmssSigBytes_eq p hp
  unfold shake.slh.slh_verify_internal slh.slh_verify_internal_with
  let* ⟨ sig_bytes, sig_bytes_post, sig_bytes_post1 ⟩ ← sig_bytes_spec
  split
  · rename_i hlen
    have : sig.val.length ≠ (paramsS p).sigBytes := by
      simp only [bne_iff_ne, ne_eq] at hlen
      intro h; apply hlen; scalar_tac
    simp [Spec.slhVerifyInternal, this, sigBytes_shape]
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
    let* ⟨ digest, digest_post, digest_len ⟩ ← shake_ht_ops_h_msg_spec p
    let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
    let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
    let* ⟨ a, a_post ⟩ ← adrs_new_spec
    let* ⟨ a1, a1_post ⟩ ← with_tree_spec
    let* ⟨ a2, a2_post, a2_post1 ⟩ ← with_type_spec
    let* ⟨ adrs, adrs_post ⟩ ← with_keypair_spec
    let* ⟨ seed, seed_eq ⟩ ← shake_ht_ops_seed_ctx_spec pk_seed
    subst seed
    let* ⟨ s2, s2_post, s2_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ i2, i2_post, i2_post1 ⟩ ← md_bytes_spec
    let* ⟨ s3, s3_post, s3_len ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ pk_fors, pk_fors_post ⟩ ← shake_ht_ops_fors_pk_from_sig_spec p hp s2 s3 pk_seed adrs
      (by rw [s2_len, fors_end_post, i1_post, hp.n_eq]; omega) (by rw [s3_len, i2_post]; omega)
      (by simp [adrs_post,a2_post1])
    let* ⟨ s4, s4_post, s4_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ b, b_post ⟩ ← shake_inst_ht_verify_spec p hp pk_fors s4 pk_seed idx_tree idx_leaf pk_root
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
    simp only [vec_deref_val] at *
    simp only [Spec.slhVerifyInternal, block_shape, digestLeaf_shape, digestTree_shape, mdBytes_shape, sigBytes_shape, forsSigBytes_shape, xmssSigBytes_shape, n_shape]
    rw [← hb0, ← hb1, ← hr, ← digest_post, ← hmd, ← idx_tree_post,
      ← idx_leaf_post, ← hadrs, ← h5, ← pk_fors_post, ← h9, ← b_post]
    simp [hlen']

@[step]
theorem slh_verify_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val)) :
    shake.slh.slh_verify_internal N p m sig pk ⦃ b =>
      b = Spec.slhVerifyInternal (params p) (bytes m.val) (bytes sig.val) (bytes pk.val) ⦄ := slh_verify_internal_all_lengths p hp m sig pk hpk

@[step]
theorem shake_inst_slh_keygen_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sk_seed sk_prf pk_seed : Array U8 N) (sk pk : Slice U8)
    (hsk : sk.length = 4 * N.val) (hpk : pk.length = 2 * N.val) :
    (family.Shake.Insts.SlhdsaFamilySlhInternalOps N).slh_keygen_internal p sk_seed sk_prf pk_seed sk pk ⦃ r =>
      (bytes r.1.val, bytes r.2.val) =
        Spec.slhKeygenInternal (params p) (bytes sk_seed.val) (bytes sk_prf.val) (bytes pk_seed.val) ∧
      r.1.length = 4 * N.val ∧ r.2.length = 2 * N.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilySlhInternalOps family.Shake.Insts.SlhdsaFamilySlhInternalOps.slh_keygen_internal
  exact slh_keygen_internal_spec p hp sk_seed sk_prf pk_seed sk pk hsk hpk

@[step]
theorem shake_inst_slh_sign_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) :
    (family.Shake.Insts.SlhdsaFamilySlhInternalOps N).slh_sign_internal p m sk addrnd ⦃ sig =>
      bytes sig.val = Spec.slhSignInternal (params p) (bytes m.val) (bytes sk.val) (bytes addrnd.val) ∧
      sig.length = (paramsS p).sigBytes ⦄ := by
  dsimp only [family.Shake.Insts.SlhdsaFamilySlhInternalOps, family.Shake.Insts.SlhdsaFamilySlhInternalOps.slh_sign_internal]
  exact slh_sign_internal_all_lengths p hp m sk addrnd hsk

@[step]
theorem shake_inst_slh_verify_internal_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig pk : Slice U8)
    (hpk : pk.length = 2 * N.val) :
    (family.Shake.Insts.SlhdsaFamilySlhInternalOps N).slh_verify_internal p m sig pk ⦃ b =>
      b = Spec.slhVerifyInternal (params p) (bytes m.val) (bytes sig.val) (bytes pk.val) ⦄ := by
  dsimp only [family.Shake.Insts.SlhdsaFamilySlhInternalOps, family.Shake.Insts.SlhdsaFamilySlhInternalOps.slh_verify_internal]
  exact slh_verify_internal_all_lengths p hp m sig pk hpk

@[step]
theorem slh_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m ctx sk : Slice U8)
    (addrnd : Array U8 N) (hsk : sk.length = 4 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    shake.slh.slh_sign p m ctx sk addrnd ⦃ r =>
      r.map (fun v => bytes v.val) =
        Spec.slhSign (params p) (bytes m.val) (bytes ctx.val) (bytes sk.val) (bytes addrnd.val) ⦄ := by
  unfold shake.slh.slh_sign slh.slh_sign_with
  by_cases hc : ctx.len > 255#usize
  · have : ctx.val.length > 255 := by scalar_tac
    simp [hc, Spec.slhSign, this]
  · have hc' : ctx.length ≤ 255 := by scalar_tac
    have hc'' : ¬ ctx.val.length > 255 := by scalar_tac
    simp only [hc, ite_false]
    have hR := hm
    simp only [Room] at hR
    let* ⟨ mp, mp_post, mp_len ⟩ ← with_context_spec
    let* ⟨ v, v_post, v_len ⟩ ← shake_inst_slh_sign_internal_spec p hp (alloc.vec.Vec.deref mp) sk addrnd hsk
    simp [Spec.slhSign, hc'', v_post, mp_post]

@[step]
theorem slh_verify_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sig ctx pk : Slice U8)
    (hpk : pk.length = 2 * N.val) (hm : Room m.length (msgSlack N.val + 257)) :
    shake.slh.slh_verify N p m sig ctx pk ⦃ b =>
      b = Spec.slhVerify (params p) (bytes m.val) (bytes sig.val) (bytes ctx.val) (bytes pk.val) ⦄ := by
  unfold shake.slh.slh_verify slh.slh_verify_with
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
      simp [Spec.slhVerify, Spec.slhVerifyInternal, hc'', this, sigBytes_shape]
    · have hR := hm
      simp only [Room] at hR
      let* ⟨ mp, mp_post, mp_len ⟩ ← with_context_spec
      let* ⟨ b, b_post ⟩ ← shake_inst_slh_verify_internal_spec p hp (alloc.vec.Vec.deref mp) sig pk hpk
      simp [Spec.slhVerify, hc'', b_post, mp_post]


/-- A signature of the wrong length is rejected before the message is read: the result is the
same for every message, of any length. -/
theorem slh_verify_rejects_signature_length {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (m sig ctx pk : Slice U8) (hs : sig.length ≠ (paramsS p).sigBytes) :
    shake.slh.slh_verify N p m sig ctx pk = ok false := by
  unfold shake.slh.slh_verify slh.slh_verify_with
  obtain ⟨n, hn, hn_eq, _⟩ := spec_imp_exists (sig_bytes_spec p hp.valid)
  by_cases hc : ctx.len > 255#usize
  · simp [hc]
  · simp only [hc, hn, ite_false, bind_ok]
    simp
    intro h
    exact absurd (h.trans hn_eq) (by simpa [Slice.length] using hs)

end slhdsa.Shake
