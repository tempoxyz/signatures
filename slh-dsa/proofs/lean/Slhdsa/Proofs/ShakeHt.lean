import Slhdsa.Proofs.Ht
import Slhdsa.Proofs.ShakeXmss
open Aeneas Aeneas.Std Result
namespace slhdsa.Shake

@[step] theorem shake_inst_xmss_pk_from_sig_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (idx : U32) (sig : Slice U8) (m : Array U8 N) (seed : Array U8 N)
    (a : address.Adrs) (h : sig.length = (2 * N.val + 3 + p.hp.val) * N.val) (hidx : idx.val < 2 ^ p.hp.val) :
    family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN.xmss_pk_from_sig p idx sig m seed a ⦃ r =>
      bytes r.val = Spec.xmssPkFromSig (params p) idx.val (bytes sig.val) (bytes m.val)
        (bytes seed.val) (adrsS a) ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN.xmss_pk_from_sig
  exact xmss_pk_from_sig_spec p hp idx sig m seed a h hidx

@[step] theorem shake_inst_xmss_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (m sk : Array U8 N) (idx : U32) (seed : Array U8 N)
    (a : address.Adrs) (hidx : idx.val < 2 ^ p.hp.val) :
    family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN.xmss_sign p m sk idx seed a ⦃ r =>
      bytes r.val = Spec.xmssSign (params p) (bytes m.val) (bytes sk.val) idx.val
        (bytes seed.val) (adrsS a) ∧
      r.length = (2 * N.val + 3 + p.hp.val) * N.val ⦄ := by
  unfold family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN.xmss_sign
  exact xmss_sign_spec p hp m sk idx seed a hidx

theorem ht_verify_loop_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sig : Slice U8)
    (seed : Array U8 N) (pk_root : Array U8 N) (xs : Usize) (m0 : Spec.Bytes)
    (node : Array U8 N) (tree : U64) (leaf : U32) (j : U32) (t0 l0 : Nat)
    (hxs : xs.val = (2 * N.val + 3 + p.hp.val) * N.val)
    (hxs' : xs.val = (params p).xmssSigBytes)
    (h : sig.length = p.d.val * xs.val) (hj : j.val ≤ p.d.val) (hl : leaf.val < 2 ^ p.hp.val)
    (hinv : (bytes node.val, tree.val, leaf.val) =
      (List.range j.val).foldl (htVerifyStep (params p) (bytes sig.val) (bytes seed.val))
        (m0, t0, l0)) :
    ht.ht_verify_with_loop (family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN N) p sig seed pk_root xs node tree leaf j ⦃ b =>
      b = (((List.range p.d.val).foldl (htVerifyStep (params p) (bytes sig.val) (bytes seed.val))
          (m0, t0, l0)).1 == bytes pk_root.val) ⦄ := by
  have hv := hp.valid
  have hd : p.d.val ≤ 22 := by simpa using hv.d_le
  have hhp : p.hp.val ≤ 9 := by simpa using hv.hp_le
  have hxsb : xs.val ≤ 2432 := by rw [hxs]; exact ht_xs_le p hp
  unfold ht.ht_verify_with_loop
  apply loop.spec_decr_nat
    (measure := fun (q : Array U8 N × U64 × U32 × U32) => p.d.val - q.2.2.2.val)
    (inv := fun q => q.2.2.2.val ≤ p.d.val ∧ q.2.2.1.val < 2 ^ p.hp.val ∧
      (bytes q.1.val, q.2.1.val, q.2.2.1.val) =
        (List.range q.2.2.2.val).foldl (htVerifyStep (params p) (bytes sig.val) (bytes seed.val))
          (m0, t0, l0))
  · rintro ⟨node, tree, leaf, j⟩ ⟨hj, hl, hinv⟩
    simp only [ht.ht_verify_with_loop.body]
    simp only at hj hl hinv
    by_cases hjd : j < p.d
    · simp only [hjd, ite_true]
      have hjd' : j.val < p.d.val := by scalar_tac
      have hb1 : j.val * xs.val ≤ 22 * 2432 := Nat.mul_le_mul (by omega) hxsb
      have hb2 : j.val * xs.val + xs.val ≤ p.d.val * xs.val := by
        have : (j.val + 1) * xs.val ≤ p.d.val * xs.val := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul] at this; omega
      step as ⟨ a, a_post ⟩
      step as ⟨ a1, a1_post ⟩
      step as ⟨ adrs, adrs_post ⟩
      step as ⟨ i, i_post ⟩
      have hi : i.val = j.val := by rw [i_post]; scalar_tac
      let* ⟨ off, off_post ⟩ ← Usize.mul_spec
      let* ⟨ i1, i1_post ⟩ ← Usize.add_spec
      rw [slice_get_range_some sig off i1 (by scalar_tac) (by scalar_tac)]
      simp only [bind_ok]
      have hsl : (Slice.from (sig.val.slice off.val i1.val) (by scalar_tac)).length =
          (2 * N.val + 3 + p.hp.val) * N.val := by
        simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop]
        simp only [Slice.length] at h
        rw [i1_post, off_post, hi, ← hxs]; omega
      step with shake_inst_xmss_pk_from_sig_spec p hp leaf _ node seed adrs hsl hl as ⟨node1, node1_post⟩
      have hlt : p.hp.val < 64 := by omega
      step as ⟨i2, i2_post, i2_bv⟩
      have h2 : i2.val = 2 ^ p.hp.val := ht_shl_val i2 p.hp hhp i2_post
      have hpos : 0 < 2 ^ p.hp.val := by positivity
      let* ⟨ i3, i3_post, _ ⟩ ← U64.sub_spec
      step as ⟨i4, i4_post⟩
      rw [core.convert.num.TryFromU32U64.try_from.eq_def,
        tryFromUScalar_ok .U32 i4 (by simpa using ht_leaf_bound tree i3 i4 p.hp.val hhp (by omega) i4_post)]
      simp only [bind_ok, result_expect_Ok]
      let* ⟨ tree1, tree1_post, _ ⟩ ← U64.ShiftRight_spec
      let* ⟨ j1, j1_post ⟩ ← U32.add_spec
      have h5 : (UScalar.cast UScalarTy.U32 i4).val = tree.val % 2 ^ p.hp.val :=
        ht_leaf_val tree i3 i4 p.hp hhp (by omega) i4_post
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [h5]; exact Nat.mod_lt _ (by positivity)
      · rw [j1_post, List.range_succ, List.foldl_append, ← hinv]
        simp only [List.foldl_cons, List.foldl_nil, htVerifyStep]
        have hs' : bytes (sig.val.slice off.val i1.val) = List.take (params p).xmssSigBytes
            (List.drop (j.val * (params p).xmssSigBytes) (bytes sig.val)) := by
          rw [← hxs']
          simp [List.slice, i1_post, off_post, hi]
        have ha : adrsS adrs = { Spec.Adrs.zero with layer := j.val, tree := tree.val } := by
          simp [adrsS, adrs_post, a1_post, a_post, Spec.Adrs.zero]
        simp only [show (params p).hp = p.hp.val from rfl]
        rw [node1_post, Slice.from_val, hs', ha, h5, tree1_post]
    · simp only [hjd, ite_false]
      have : j.val = p.d.val := by scalar_tac
      step as ⟨ b, b_post ⟩
      rw [← this, ← hinv, b_post]
      by_cases hn : node.val = pk_root.val
      · simp [hn]
      · have : bytes node.val ≠ bytes pk_root.val := fun hb => hn (ht_bytes_injective hb)
        simp [hn, this]
  · exact ⟨hj, hl, hinv⟩

@[step]
theorem ht_verify_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m : Array U8 N) (sig : Slice U8)
    (seed : Array U8 N) (idx_tree : U64) (idx_leaf : U32) (pk_root : Array U8 N)
    (h : sig.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val))
    (hl : idx_leaf.val < 2 ^ p.hp.val) :
    shake.ht.ht_verify p m sig seed idx_tree idx_leaf pk_root ⦃ b =>
      b = Spec.htVerify (params p) (bytes m.val) (bytes sig.val) (bytes seed.val) idx_tree.val
        idx_leaf.val (bytes pk_root.val) ⦄ := by
  have hv := hp.valid
  unfold shake.ht.ht_verify ht.ht_verify_with
  let* ⟨xs, hxs, hxs'⟩ ← xmss_sig_bytes_spec p hv
  have hxs2 : xs.val = (2 * N.val + 3 + p.hp.val) * N.val := by rw [hxs, hp.n_eq]
  apply WP.spec_mono (ht_verify_loop_spec p hp sig seed pk_root xs (bytes m.val) m idx_tree idx_leaf
    0#u32 idx_tree.val idx_leaf.val hxs2 hxs' (by rw [h, hxs2]) (by simp) hl (by simp))
  intro b hb
  rw [hb, htVerify_eq]
  simp only [show (params p).d = p.d.val from rfl]

theorem ht_next_message_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (j idx : U32)
    (sig : Slice U8) (m : Array U8 N) (seed : Array U8 N) (a : address.Adrs)
    (hj : j.val < p.d.val) (h : sig.length = (2 * N.val + 3 + p.hp.val) * N.val) (hidx : idx.val < 2 ^ p.hp.val) :
    ht.next_message_with (family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN N) p j idx sig m seed a ⦃ r =>
      bytes r.val = if j.val + 1 < p.d.val then Spec.xmssPkFromSig (params p) idx.val (bytes sig.val) (bytes m.val)
        (bytes seed.val) (adrsS a) else bytes m.val ⦄ := by
  have hd : p.d.val ≤ 22 := by simpa using hp.valid.d_le
  unfold ht.next_message_with
  step as ⟨next, hnext⟩
  split
  · rename_i active
    rw [if_pos (by scalar_tac)]
    exact shake_inst_xmss_pk_from_sig_spec p hp idx sig m seed a h hidx
  · rename_i inactive
    simp only [WP.spec_ok, if_neg (by scalar_tac : ¬ j.val + 1 < p.d.val)]

theorem ht_sign_loop_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N)
    (seed : Array U8 N) (m0 : Spec.Bytes)
    (sig : alloc.vec.Vec U8) (root : Array U8 N) (tree : U64) (leaf : U32) (j : U32) (t0 l0 : Nat)
    (hj : j.val ≤ p.d.val) (hl : leaf.val < 2 ^ p.hp.val)
    (hlen : sig.length = (2 * N.val + 3 + p.hp.val) * N.val * j.val)
    (hinv : (bytes sig.val, bytes root.val, tree.val, leaf.val) =
      (List.range j.val).foldl (signNext p.d.val (htSignStep (params p) (bytes sk.val) (bytes seed.val)))
        ([], m0, t0, l0)) :
    ht.ht_sign_with_loop (family.Shake.Insts.SlhdsaFamilyXmssOpsArrayU8NN N) p sk seed sig root tree leaf j ⦃ r =>
      r.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ∧ bytes r.val =
        ((List.range p.d.val).foldl (signNext p.d.val (htSignStep (params p) (bytes sk.val) (bytes seed.val)))
          ([], m0, t0, l0)).1 ⦄ := by
  have hv := hp.valid
  have hd : p.d.val ≤ 22 := by simpa using hv.d_le
  have hhp : p.hp.val ≤ 9 := by simpa using hv.hp_le
  have hxsb := ht_xs_le p hp
  generalize hX : (2 * N.val + 3 + p.hp.val) * N.val = X at *
  unfold ht.ht_sign_with_loop
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U8 × Array U8 N × U64 × U32 × U32) =>
      p.d.val - q.2.2.2.2.val)
    (inv := fun q => q.2.2.2.2.val ≤ p.d.val ∧ q.2.2.2.1.val < 2 ^ p.hp.val ∧
      q.1.length = X * q.2.2.2.2.val ∧
      (bytes q.1.val, bytes q.2.1.val, q.2.2.1.val, q.2.2.2.1.val) =
        (List.range q.2.2.2.2.val).foldl (signNext p.d.val (htSignStep (params p) (bytes sk.val) (bytes seed.val)))
          ([], m0, t0, l0))
  · rintro ⟨sig, root, tree, leaf, j⟩ ⟨hj, hl, hlen, hinv⟩
    simp only [ht.ht_sign_with_loop.body]
    simp only at hj hl hlen hinv
    by_cases hjd : j < p.d
    · simp only [hjd, ite_true]
      have hjd' : j.val < p.d.val := by scalar_tac
      have hb1 : X * j.val ≤ 2432 * 22 := Nat.mul_le_mul hxsb (by omega)
      step
      step
      step
      step with shake_inst_xmss_sign_spec p hp root sk leaf seed adrs hl as ⟨s1, s1_post, s1_len⟩
      rw [hX] at s1_len
      step with ht_next_message_spec p hp j leaf (alloc.vec.Vec.deref s1) root seed
        adrs hjd' (by simp [s1_len, hX]) hl as ⟨root1, root1_post⟩
      step with ht_extend_from_slice_spec sig (alloc.vec.Vec.deref s1) (by simp; scalar_tac)
        as ⟨sig1, sig1_post, sig1_len⟩
      have hlt : p.hp.val < 64 := by omega
      step as ⟨i, i_post, i_bv⟩
      have h2 : i.val = 2 ^ p.hp.val := ht_shl_val i p.hp hhp i_post
      have hpos : 0 < 2 ^ p.hp.val := by positivity
      let* ⟨ i1, i1_post, _ ⟩ ← U64.sub_spec
      step as ⟨i2, i2_post⟩
      rw [core.convert.num.TryFromU32U64.try_from.eq_def,
        tryFromUScalar_ok .U32 i2 (by simpa using ht_leaf_bound tree i1 i2 p.hp.val hhp (by omega) i2_post)]
      simp only [bind_ok, result_expect_Ok]
      let* ⟨ tree1, tree1_post, _ ⟩ ← U64.ShiftRight_spec
      let* ⟨ j1, j1_post ⟩ ← U32.add_spec
      have h5 : (UScalar.cast UScalarTy.U32 i2).val = tree.val % 2 ^ p.hp.val :=
        ht_leaf_val tree i1 i2 p.hp hhp (by omega) i2_post
      have ha : adrsS adrs = { Spec.Adrs.zero with layer := j.val, tree := tree.val } := by
        simp [adrsS, adrs_post, a1_post, a_post, Spec.Adrs.zero]
      refine ⟨by scalar_tac, ?_, ?_, ?_, by scalar_tac⟩
      · rw [h5]; exact Nat.mod_lt _ hpos
      · simp only [sig1_len, vec_deref_length, hlen, s1_len, j1_post]; ring
      · rw [j1_post, List.range_succ, List.foldl_append, ← hinv]
        simp only [List.foldl_cons, List.foldl_nil, signNext, htSignStep, show (params p).hp = p.hp.val from rfl]
        rw [sig1_post, root1_post, bytes_append, vec_deref_val, s1_post,
          ha, h5, tree1_post]
    · simp only [hjd, ite_false]
      have : j.val = p.d.val := by scalar_tac
      simp only [WP.spec_ok]
      subst hX
      refine ⟨?_, by simpa only [this] using congrArg Prod.fst hinv⟩
      rw [hlen, this, Nat.mul_comm]
  · exact ⟨hj, hl, hlen, hinv⟩

@[step]
theorem ht_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (m sk : Array U8 N)
    (seed : Array U8 N) (idx_tree : U64) (idx_leaf : U32)
    (hl : idx_leaf.val < 2 ^ p.hp.val) :
    shake.ht.ht_sign p m sk seed idx_tree idx_leaf ⦃ r =>
      bytes r.val = Spec.htSign (params p) (bytes m.val) (bytes sk.val) (bytes seed.val)
        idx_tree.val idx_leaf.val ∧
      r.length = p.d.val * ((2 * N.val + 3 + p.hp.val) * N.val) ⦄ := by
  unfold shake.ht.ht_sign ht.ht_sign_with
  apply WP.spec_mono
  · exact ht_sign_loop_spec p hp sk seed (bytes m.val) (alloc.vec.Vec.new U8) m idx_tree idx_leaf 0#u32
      idx_tree.val idx_leaf.val (by simp) hl (by simp) (by simp)
  · intro r ⟨h1, h2⟩
    exact ⟨by rw [htSign_eq]; exact h2.trans (signNext_signature _ _ _), h1⟩

end slhdsa.Shake
