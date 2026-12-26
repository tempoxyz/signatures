import Armwide.ForsTree.Sign
import Armplatform.WideForsDispatch
import Armplatform.Internal
import Armwide.Hypertree
open Aeneas Aeneas.Std Result
namespace slhdsa.NativeArmSignature
open Armwide.Public.Dispatcher (Cpu)
open Armwide.Keygen (Features)
noncomputable section
variable [cpu : Cpu] [features : Features]
abbrev ht.ht_sign {N : Usize} := @Armwide.Hypertree.ht.ht_sign cpu features N
abbrev ht.ht_verify {N : Usize} := @Armwide.Hypertree.ht.ht_verify cpu features N
abbrev fors.fors_sign {N : Usize} := @ArmForsTree.Entry.fors.fors_sign cpu features N
abbrev fors.fors_pk_from_sig {N : Usize} := @WideFors.dispatch N (ok cpu.wide) features.sha512 features.sha512
abbrev hash.prf_msg {N : Usize} := @AppleInternal.slhdsa.hash.prf_msg N
abbrev hash.h_msg {N : Usize} := @AppleInternal.slhdsa.hash.h_msg N

def family.Sha2.Insts.SlhdsaFamilyFamilySeedN.prf_msg {N : Std.Usize} := @hash.prf_msg N
def family.Sha2.Insts.SlhdsaFamilyFamilySeedN.h_msg {N : Std.Usize} := @hash.h_msg N
def family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_sign {N : Std.Usize} := @fors.fors_sign cpu features N
def family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_pk_from_sig {N : Std.Usize} := @fors.fors_pk_from_sig cpu features N
def family.Sha2.Insts.SlhdsaFamilyFamilySeedN (N : Std.Usize) : family.Family family.Sha2 (slhdsa.hash.Seed N) N := {
  seed_ctx := slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.seed_ctx
  thash_pair := slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.thash_pair
  prf_msg := @family.Sha2.Insts.SlhdsaFamilyFamilySeedN.prf_msg N
  h_msg := @family.Sha2.Insts.SlhdsaFamilyFamilySeedN.h_msg N
  wots_pk_gen := slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_pk_gen
  wots_sign := slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_sign
  wots_pk_from_sig := slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.wots_pk_from_sig
  fors_sign := @family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_sign cpu features N
  fors_pk_from_sig := @family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_pk_from_sig cpu features N
}
def family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_sign {N : Std.Usize} := @ht.ht_sign cpu features N
def family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_verify {N : Std.Usize} := @ht.ht_verify cpu features N
def family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN (N : Std.Usize) : family.HtOps family.Sha2 (slhdsa.hash.Seed N) N := {
  FamilyInst := family.Sha2.Insts.SlhdsaFamilyFamilySeedN N
  ht_sign := @family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_sign cpu features N
  ht_verify := @family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_verify cpu features N
}

def slh.slh_sign_internal {N : Std.Usize} (p : params.Params) (m : Slice Std.U8) (sk : Slice Std.U8) (addrnd : Array Std.U8 N) : Result (alloc.vec.Vec Std.U8) :=
  slhdsa.slh.slh_sign_internal_with (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N) p m sk addrnd

def slh.slh_verify_internal (N : Std.Usize) (p : params.Params) (m : Slice Std.U8) (sig : Slice Std.U8) (pk : Slice Std.U8) : Result Bool :=
  slhdsa.slh.slh_verify_internal_with (family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN N) p m sig pk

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
  unfold slh.slh_sign_internal slhdsa.slh.slh_sign_internal_with
  dsimp only [family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN, family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_sign, family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.prf_msg, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.h_msg, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_sign, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_pk_from_sig, slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.seed_ctx]
  let* ⟨ sk_seed, sk_seed_post ⟩ ← block_spec
  let* ⟨ sk_prf, sk_prf_post ⟩ ← block_spec
  let* ⟨ pk_seed, pk_seed_post ⟩ ← block_spec
  let* ⟨ pk_root, pk_root_post ⟩ ← block_spec
  let* ⟨ r, r_post ⟩ ← AppleInternal.slhdsa.prf_msg_spec (paramsS p) hp.n hp.nok
  let* ⟨ digest, digest_post, digest_len ⟩ ← AppleInternal.slhdsa.h_msg_spec p hv hp.n_eq
  let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
  let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
  let* ⟨ a, a_post ⟩ ← adrs_new_spec
  let* ⟨ a1, a1_post ⟩ ← with_tree_spec
  let* ⟨ a2, a2_post, a2_post1 ⟩ ← slhdsa.with_type_spec
  let* ⟨ adrs, adrs_post ⟩ ← slhdsa.with_keypair_spec
  let* ⟨ seed, seed_pk, seed_ok ⟩ ← seed_ctx_spec hp.nok
  let* ⟨ i, i_post, i_post1 ⟩ ← md_bytes_spec
  let* ⟨ md, md_post, md_len ⟩ ← alloc.vec.Vec.index_Range_spec
  let* ⟨ sig_fors, sig_fors_post, sig_fors_len ⟩ ← ArmForsTree.Entry.fors_sign_spec p hp md sk_seed seed seed_ok adrs
    (by simp [adrsS, adrs_post, a2_post1, Spec.FORS_TREE, global_simps])
  let* ⟨ pk_fors, pk_fors_post ⟩ ← WideFors.dispatch_fips cpu.wide features.sha512 features.sha512 p hp (alloc.vec.Vec.deref sig_fors) md seed
    seed_ok adrs
  let* ⟨ sig_ht, sig_ht_post, sig_ht_len ⟩ ← Armwide.Hypertree.ht_sign_spec p hp pk_fors sk_seed seed seed_ok idx_tree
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
  unfold slh.slh_verify_internal slhdsa.slh.slh_verify_internal_with
  dsimp only [family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN, family.Sha2.Insts.SlhdsaFamilyHtOpsSeedN.ht_verify, family.Sha2.Insts.SlhdsaFamilyFamilySeedN, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.h_msg, family.Sha2.Insts.SlhdsaFamilyFamilySeedN.fors_pk_from_sig, slhdsa.family.Sha2.Insts.SlhdsaFamilyFamilySeedN.seed_ctx]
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
    let* ⟨ digest, digest_post, digest_len ⟩ ← AppleInternal.slhdsa.h_msg_spec p hv hp.n_eq
    let* ⟨ idx_tree, idx_tree_post, idx_tree_lt ⟩ ← digest_tree_spec
    let* ⟨ idx_leaf, idx_leaf_post, idx_leaf_lt ⟩ ← digest_leaf_spec
    let* ⟨ a, a_post ⟩ ← adrs_new_spec
    let* ⟨ a1, a1_post ⟩ ← with_tree_spec
    let* ⟨ a2, a2_post, a2_post1 ⟩ ← slhdsa.with_type_spec
    let* ⟨ adrs, adrs_post ⟩ ← slhdsa.with_keypair_spec
    let* ⟨ seed, seed_pk, seed_ok ⟩ ← seed_ctx_spec hp.nok
    let* ⟨ s2, s2_post, s2_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ i2, i2_post, i2_post1 ⟩ ← md_bytes_spec
    let* ⟨ s3, s3_post, s3_len ⟩ ← alloc.vec.Vec.index_Range_spec
    let* ⟨ pk_fors, pk_fors_post ⟩ ← WideFors.dispatch_fips cpu.wide features.sha512 features.sha512 p hp s2 s3 seed seed_ok adrs
      (by rw [s2_len, fors_end_post, i1_post, hp.n_eq]; omega) (by rw [s3_len, i2_post]; omega)
    let* ⟨ s4, s4_post, s4_len ⟩ ← core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    let* ⟨ b, b_post ⟩ ← Armwide.Hypertree.ht_verify_spec p hp pk_fors s4 seed seed_ok idx_tree idx_leaf pk_root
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


end
end slhdsa.NativeArmSignature
