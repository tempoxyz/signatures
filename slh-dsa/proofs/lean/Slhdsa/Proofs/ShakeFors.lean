import Slhdsa.Proofs.Fors
import Slhdsa.Proofs.ShakeXmss

open Aeneas Aeneas.Std Result
namespace slhdsa.Shake
attribute [local step] fors_extend_from_slice_spec
attribute [local simp] fors_FORS_PRF_eq fors_FORS_ROOTS_eq

@[step]
theorem fors_sk_gen_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N)
    (seed : Array U8 N) (a : address.Adrs) (idx : U32) :
    shake.fors.fors_sk_gen sk seed a idx ⦃ r =>
      bytes r.val = Spec.forsSkGen (params p) (bytes sk.val) (bytes seed.val) (adrsS a)
        idx.val ⦄ := by
  unfold shake.fors.fors_sk_gen
  have hN32 := hp.le32
  let* ⟨ a1, a1_post, a1_post1 ⟩ ← with_type_spec
  let* ⟨ a2, a2_post ⟩ ← with_keypair_spec
  let* ⟨ a3, a3_post ⟩ ← with_word3_spec
  let* ⟨r, hr⟩ ← thash_spec
  simpa only [Spec.forsSkGen, Spec.PRF, params, hp.n_eq, paramsS_n, a3_post, a2_post, a1_post1,
    adrsS, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, fors_FORS_PRF_eq, show (6#u32).val = 6 by decide, show (0#u32).val = 0 by decide] using hr

theorem fors_node_spec_aux {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N)
    (seed : Array U8 N) (a : address.Adrs) (n : Nat) :
    ∀ (i z : U32), z.val = n → (i.val + 1) * 2 ^ n < 2 ^ 32 →
    shake.fors.fors_node sk i z seed a ⦃ r =>
      bytes r.val = Spec.forsNode (params p) (bytes sk.val) i.val n (bytes seed.val)
        (adrsS a) ⦄ := by
  induction n with
  | zero =>
    intro i z hz h
    have hz0 : z = 0#u32 := by scalar_tac
    unfold shake.fors.fors_node
    step as ⟨addr, ha⟩
    step as ⟨addr1, ha1⟩
    simp only [hz0, ↓reduceIte]
    let* ⟨v, hv⟩ ← fors_sk_gen_spec p hp
    let* ⟨r, hr⟩ ← thash_spec
    simpa only [Spec.forsNode, Spec.F, params, paramsS_n, hp.n_eq, ha, ha1, hz0, adrsS, hv, show (0#u32).val = 0 by decide] using hr
  | succ n ih =>
    intro i z hz h
    have nz : z ≠ 0#u32 := by scalar_tac
    unfold shake.fors.fors_node
    step as ⟨addr, ha⟩
    step as ⟨addr1, ha1⟩
    simp only [nz, ↓reduceIte]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 : (2 * i.val + 1 + 1) * 2 ^ n < 2 ^ 32 := by
      have : (2 * i.val + 1 + 1) * 2 ^ n = (i.val + 1) * 2 ^ (n + 1) := by ring
      omega
    have h2 : (2 * i.val + 1) * 2 ^ n < 2 ^ 32 := by nlinarith
    have h3 : 2 * i.val + 2 ≤ 2 ^ 32 := by nlinarith
    step as ⟨i1, i1_post⟩
    step as ⟨i2, i2_post⟩
    step with ih i1 i2 (by scalar_tac) (by rw [i1_post]; ring_nf; ring_nf at h2; omega)
    step as ⟨i3, i3_post⟩
    step with ih i3 i2 (by scalar_tac) (by rw [i3_post, i1_post]; ring_nf; ring_nf at h1; omega)
    step with pair_spec as ⟨r, hr⟩
    rw [i3_post, i1_post] at right_post
    rw [i1_post] at left_post
    simpa only [Spec.forsNode, Spec.H, params, hp.n_eq, paramsS_n, adrsS, ha1, ha, hz, left_post, right_post] using hr

@[step]
theorem fors_node_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N) (i z : U32)
    (seed : Array U8 N) (a : address.Adrs)
    (h : (i.val + 1) * 2 ^ z.val < 2 ^ 32) :
    shake.fors.fors_node sk i z seed a ⦃ r =>
      bytes r.val = Spec.forsNode (params p) (bytes sk.val) i.val z.val (bytes seed.val)
        (adrsS a) ⦄ :=
  fors_node_spec_aux p hp sk seed a z.val i z rfl h

theorem fors_sign_inner_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N)
    (seed : Array U8 N) (a : address.Adrs)
    (sig : alloc.vec.Vec U8) (i idx j : U32) (S0 : Spec.Bytes) (L0 : Nat)
    (hi : i.val < p.k.val) (hidx : idx.val < 2 ^ p.a.val) (hj : j.val ≤ p.a.val)
    (hL : L0 ≤ 100000) (hlen : sig.length = L0 + j.val * N.val)
    (hinv : bytes sig.val = S0 ++ (List.range j.val).flatMap
      (forsAuth (params p) (bytes sk.val) (bytes seed.val) (adrsS a) i.val idx.val)) :
    shake.fors.fors_sign_loop0_loop0 sk seed a p.a sig i idx j ⦃ r =>
      r.length = L0 + p.a.val * N.val ∧
      bytes r.val = S0 ++ (List.range p.a.val).flatMap
        (forsAuth (params p) (bytes sk.val) (bytes seed.val) (adrsS a) i.val idx.val) ⦄ := by
  have hn : N.val ≤ 32 := hp.le32
  have hv := hp.valid
  have ha14 : p.a.val ≤ 14 := hv.a_le
  have hk35 : p.k.val ≤ 35 := hv.k_le
  unfold shake.fors.fors_sign_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U8 × U32) => p.a.val - q.2.val)
    (inv := fun q => q.2.val ≤ p.a.val ∧ q.1.length = L0 + q.2.val * N.val ∧
      bytes q.1.val = S0 ++ (List.range q.2.val).flatMap
        (forsAuth (params p) (bytes sk.val) (bytes seed.val) (adrsS a) i.val idx.val))
  · rintro ⟨sig, j⟩ ⟨hj, hlen, hinv⟩
    simp only [shake.fors.fors_sign_loop0_loop0.body]
    simp only at hj hlen hinv
    by_cases hjA : j < p.a
    · simp only [hjA, ↓reduceIte]
      have hjlt : j.val < p.a.val := by scalar_tac
      have hjn : j.val * N.val ≤ 14 * 32 := Nat.mul_le_mul (by omega) hn
      obtain ⟨ha1, ha2, ha3⟩ :=
        fors_inner_arith p.a.val i.val idx.val j.val ha14 (by omega) hidx hjlt
      step as ⟨i1, i1_post⟩
      step as ⟨s, s_post⟩
      step as ⟨i2, i2_post⟩
      step as ⟨i3, i3_post⟩
      have hs : s.val = (idx.val / 2 ^ j.val) ^^^ 1 := by
        rw [s_post, UScalar.val_xor, i1_post, Nat.shiftRight_eq_div_pow]; rfl
      have hi3 : i3.val = i.val * 2 ^ (p.a.val - j.val) := by
        rw [i3_post, i2_post]; simpa [U32.size, U32.numBits] using ha1
      step as ⟨o4, r4, ho4, hr4⟩
      step as ⟨i4, i4_post⟩
      have hi4 : i4.val = i.val * 2 ^ (p.a.val - j.val) + ((idx.val / 2 ^ j.val) ^^^ 1) := by
        rw [i4_post, hr4, hi3, hs]
      step with fors_node_spec p hp sk i4 j seed a (by rw [hi4]; exact ha3)
        as ⟨node, node_post⟩
      step as ⟨s1, s1_post⟩
      step as ⟨sig1, sig1_post, sig1_len⟩
      step as ⟨j1, j1_post⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [sig1_len, hlen, s1_post, j1_post, Nat.add_mul]; simp; omega
      · rw [sig1_post, bytes_append, hinv, j1_post, fors_flatMap_range_succ _ j.val]
        simp [show (params p).a = p.a.val from rfl, forsAuth, node_post, hi4, s1_post]
    · simp only [hjA, ↓reduceIte]
      have hjeq : j.val = p.a.val := by scalar_tac
      rw [hjeq] at hlen hinv
      simp [hlen, hinv]
  · exact ⟨hj, hlen, hinv⟩

/-- The part of a FORS signature for tree `i`: the secret value and its authentication path. -/
theorem fors_sign_loop_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (sk : Array U8 N)
    (seed : Array U8 N) (a : address.Adrs)
    (indices : alloc.vec.Vec U32) (sig : alloc.vec.Vec U8) (i : U32)
    (hlenI : indices.length = p.k.val) (hbd : ∀ d ∈ indices.val, d.val < 2 ^ p.a.val)
    (hi : i.val ≤ p.k.val) (hlen : sig.length = i.val * (1 + p.a.val) * N.val)
    (hinv : bytes sig.val = (List.range i.val).flatMap
      (forsSignTree (params p) (bytes sk.val) (bytes seed.val) (adrsS a) (nats indices.val))) :
    shake.fors.fors_sign_loop0 p.k sk seed a p.a indices sig i ⦃ r =>
      r.length = p.k.val * (1 + p.a.val) * N.val ∧
      bytes r.val = (List.range p.k.val).flatMap
        (forsSignTree (params p) (bytes sk.val) (bytes seed.val) (adrsS a) (nats indices.val)) ⦄ := by
  have hn : N.val ≤ 32 := hp.le32
  have hv := hp.valid
  have ha14 : p.a.val ≤ 14 := hv.a_le
  have hk35 : p.k.val ≤ 35 := hv.k_le
  unfold shake.fors.fors_sign_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : alloc.vec.Vec U8 × U32) => p.k.val - q.2.val)
    (inv := fun q => q.2.val ≤ p.k.val ∧ q.1.length = q.2.val * (1 + p.a.val) * N.val ∧
      bytes q.1.val = (List.range q.2.val).flatMap
        (forsSignTree (params p) (bytes sk.val) (bytes seed.val) (adrsS a) (nats indices.val)))
  · rintro ⟨sig, i⟩ ⟨hi, hlen, hinv⟩
    simp only [shake.fors.fors_sign_loop0.body]
    simp only at hi hlen hinv
    by_cases hiK : i < p.k
    · simp only [hiK, ↓reduceIte]
      have hilt : i.val < p.k.val := by scalar_tac
      have hbound : i.val * (1 + p.a.val) * N.val ≤ 35 * 15 * 32 :=
        Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hn
      obtain ⟨hs1, hs2⟩ := fors_shl_arith p.a.val i.val ha14 (by omega)
      step as ⟨i1, i1_post⟩
      have hi1 : i1.val = i.val := by rw [i1_post]; simp
      step with slice_get_usize_spec (alloc.vec.Vec.deref indices) i1 (by simp [Slice.length, alloc.vec.Vec.deref, hi1, hlenI]; omega) as ⟨o_idx, o_idx_post⟩
      step with option_expect_some_spec _ _ o_idx_post as ⟨idx, idx_post⟩
      have hidx : idx.val < 2 ^ p.a.val := by
        rw [idx_post]; exact hbd _ (by simpa [alloc.vec.Vec.deref] using List.getElem_mem (l := (alloc.vec.Vec.deref indices).val) (n := i1.val) (by simp [alloc.vec.Vec.deref, hi1, hlenI]; omega))
      have hind : (nats indices.val)[i.val]! = idx.val := by
        have hltI : i.val < indices.val.length := by scalar_tac
        rw [fors_nats_getElem! _ _ hltI, idx_post]
        simp [alloc.vec.Vec.deref, hi1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hltI]
      step as ⟨i2, i2_post⟩
      have hi2 : i2.val = i.val * 2 ^ p.a.val := by
        rw [i2_post]; simpa [U32.size, U32.numBits] using hs1
      step as ⟨o3, r3, ho3, hr3⟩
      step as ⟨i3, i3_post⟩
      have hi3 : i3.val = i.val * 2 ^ p.a.val + idx.val := by rw [i3_post, hr3, hi2]
      step with fors_sk_gen_spec p hp sk seed a i3 as ⟨sk1, sk1_post⟩
      step as ⟨s, s_post⟩
      step as ⟨sig1, sig1_post, sig1_len⟩
      have hl1 : sig1.length = sig.length + N.val := by
        rw [sig1_len]; simp [s_post]
      step with fors_sign_inner_spec p hp sk seed a sig1 i idx 0#u32 (bytes sig1.val) sig1.length
        hilt hidx (by simp) (by omega) (by simp) (by simp)
        as ⟨sig2, sig2_len, sig2_post⟩
      step as ⟨i4, i4_post⟩
      refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
      · rw [sig2_len, hl1, hlen, i4_post]; ring
      · rw [sig2_post, sig1_post, bytes_append, hinv, i4_post, fors_flatMap_range_succ _ i.val]
        simp [show (params p).a = p.a.val from rfl, forsSignTree, hind, sk1_post, hi3, s_post]
    · simp only [hiK, ↓reduceIte]
      have hieq : i.val = p.k.val := by scalar_tac
      rw [hieq] at hlen hinv
      simp [hlen, hinv]
  · exact ⟨hi, hlen, hinv⟩

@[step]
theorem fors_sign_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N) (md : Slice U8)
    (sk : Array U8 N) (seed : Array U8 N) (a : address.Adrs)
    (hmd : md.length = (p.k.val * p.a.val + 7) / 8) :
    shake.fors.fors_sign p md sk seed a ⦃ r =>
      bytes r.val = Spec.forsSign (params p) (bytes md.val) (bytes sk.val) (bytes seed.val)
        (adrsS a) ∧
      r.length = p.k.val * (1 + p.a.val) * N.val ⦄ := by
  have hv := hp.valid
  have ha1 : 1 ≤ p.a.val := hv.a_pos
  have ha14 : p.a.val ≤ 14 := hv.a_le
  unfold shake.fors.fors_sign
  step as ⟨i, i_post⟩
  have hi : i.val = p.k.val := by rw [i_post]; simp
  step with base_2b_spec md p.a i (by omega) (by rw [hi, hmd]; omega)
    as ⟨indices, hind, hlenI, hbd⟩
  rw [hi] at hind hlenI
  apply WP.spec_mono
  · exact fors_sign_loop_spec p hp sk seed a indices (alloc.vec.Vec.new U8) 0#u32
      (by simpa using hlenI) hbd (by simp) (by simp) (by simp)
  · intro r ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    rw [forsSign_eq, h2, hind]; rfl



theorem fors_pk_from_sig_climb_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sig : Slice U8) (seed : Array U8 N) (a : address.Adrs)
    (offset : Usize) (root : Array U8 N) (index h : U32) (c leaf : Nat)
    (n0 : Spec.Bytes) (idx0 : Nat)
    (hlen : (offset.val + 1 + p.a.val) * N.val ≤ sig.length)
    (hh : p.a.val ≤ 31) (hkh : h.val ≤ p.a.val)
    (hidx : index.val = c * 2 ^ (p.a.val - h.val) + leaf / 2 ^ h.val)
    (hinv : (bytes root.val, index.val) =
      (List.range h.val).foldl (climbStep (params p) leaf
        (((bytes sig.val).drop ((offset.val + 1) * N.val)).take (p.a.val * N.val))
        (bytes seed.val) (adrsS a)) (n0, idx0)) :
    shake.fors.fors_pk_from_sig_loop0_loop0 p.a sig seed a.layer a.tree a.typ a.keypair a.word2 a.word3
      offset root index h ⦃ r =>
      bytes r.val = ((List.range p.a.val).foldl (climbStep (params p) leaf
        (((bytes sig.val).drop ((offset.val + 1) * N.val)).take (p.a.val * N.val))
        (bytes seed.val) (adrsS a)) (n0, idx0)).1 ⦄ := by
  have hN32 : N.val ≤ 32 := hp.le32
  have h1l : offset.val + 1 + p.a.val ≤ sig.length := by
    have hN1 : 1 ≤ N.val := by rcases hp.nok with h | h | h <;> omega
    nlinarith
  have hmax : offset.val + 1 + p.a.val ≤ Usize.max := by
    have := sig.property; simp only [Slice.length] at h1l; omega
  unfold shake.fors.fors_pk_from_sig_loop0_loop0
  apply loop.spec_decr_nat
    (measure := fun (q : Array U8 N × U32 × U32) => p.a.val - q.2.2.val)
    (inv := fun q => q.2.2.val ≤ p.a.val ∧
      q.2.1.val = c * 2 ^ (p.a.val - q.2.2.val) + leaf / 2 ^ q.2.2.val ∧
      (bytes q.1.val, q.2.1.val) =
        (List.range q.2.2.val).foldl (climbStep (params p) leaf
          (((bytes sig.val).drop ((offset.val + 1) * N.val)).take (p.a.val * N.val))
          (bytes seed.val) (adrsS a)) (n0, idx0))
  · rintro ⟨root, index, k⟩ ⟨hk, hidx, hinv⟩
    simp only [shake.fors.fors_pk_from_sig_loop0_loop0.body]
    simp only at hk hidx hinv
    split
    · rename_i hlt
      have hklt : k.val < p.a.val := by scalar_tac
      step as ⟨i7, i7_post⟩
      step as ⟨i8, i8_post⟩
      have hi8 : i8.val = k.val := by rw [i8_post]; simp
      step as ⟨i9, i9_post⟩
      have hblk : (i9.val + 1) * N.val ≤ sig.length := by
        have : i9.val + 1 ≤ offset.val + 1 + p.a.val := by omega
        exact le_trans (Nat.mul_le_mul_right N.val this) hlen
      let* ⟨ sibling, sibling_post ⟩ ← block_spec N sig i9 hblk
      step as ⟨parent, parent_post⟩
      step as ⟨o_k, r_k, ho_k, hr_k⟩
      step as ⟨i10, i10_post_eq⟩
      have i10_post : i10.val = k.val + 1 := by rw [i10_post_eq, hr_k]
      let* ⟨ a1, a1_post ⟩ ← with_word2_spec
      let* ⟨ a2, a2_post ⟩ ← with_word3_spec
      let* ⟨ i11, i11_post, i11_post1 ⟩ ← UScalar.and_spec
      have hpar : parent.val = index.val / 2 := by
        rw [parent_post]; simp [Nat.shiftRight_eq_div_pow]
      have hi11 : i11.val = index.val % 2 := by
        rw [i11_post]; simp [Nat.and_one_is_mod]
      have hpow : 2 ^ (p.a.val - k.val) = 2 * 2 ^ (p.a.val - (k.val + 1)) := by
        have : p.a.val - k.val = (p.a.val - (k.val + 1)) + 1 := by omega
        rw [this, pow_succ]; ring
      have hidx' : index.val = 2 * (c * 2 ^ (p.a.val - (k.val + 1))) + leaf / 2 ^ k.val := by
        rw [hidx, hpow]; ring
      have hmod : index.val % 2 = (leaf / 2 ^ k.val) % 2 := by
        rw [hidx']; omega
      have hdiv : index.val / 2 = c * 2 ^ (p.a.val - (k.val + 1)) + leaf / 2 ^ (k.val + 1) := by
        rw [hidx', pow_succ, ← Nat.div_div_eq_div_mul]; omega
      have hsib : bytes sibling.val = Spec.block (params p)
          (((bytes sig.val).drop ((offset.val + 1) * N.val)).take (p.a.val * N.val)) k.val := by
        rw [bytes_block (params p) sig.val sibling.val i9.val (by rw [sibling_post, show (params p).n = _ from hp.n]),
          i9_post, i7_post, hi8, ← show (params p).n = _ from hp.n]
        exact (block_drop_take (params p) _ _ _ _ hklt).symm
      have hadrs : adrsS a2 = { adrsS a with word2 := k.val + 1, word3 := index.val / 2 } := by
        simp [adrsS, a2_post, a1_post, i10_post, hpar]
      by_cases h3 : i11 = 0#u32
      · simp only [h3, ↓reduceIte]
        have heven : (leaf / 2 ^ k.val) % 2 = 0 := by
          rw [← hmod, ← hi11, h3]; rfl
        let* ⟨ node1, node1_post ⟩ ← pair_spec
        let* ⟨ k1, k1_post ⟩ ← U32.add_spec
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [k1_post, hpar, hdiv]
        · rw [k1_post, List.range_succ, List.foldl_append, ← hinv]
          simp [climbStep, heven, node1_post, hadrs, hsib, hpar, Spec.H, params, paramsS_n, hp.n_eq]
      · simp only [h3, ↓reduceIte]
        have hodd : ¬ (leaf / 2 ^ k.val) % 2 = 0 := by
          rw [← hmod, ← hi11]; intro h0; apply h3; scalar_tac
        have hsub : (index.val - 1) / 2 = index.val / 2 := by omega
        let* ⟨ node1, node1_post ⟩ ← pair_spec
        let* ⟨ k1, k1_post ⟩ ← U32.add_spec
        refine ⟨by scalar_tac, ?_, ?_, by scalar_tac⟩
        · rw [k1_post, hpar, hdiv]
        · rw [k1_post, List.range_succ, List.foldl_append, ← hinv]
          simp [climbStep, hodd, node1_post, hadrs, hsib, hpar, hsub, Spec.H, params, paramsS_n, hp.n_eq]
    · rename_i hge
      have hkh : k.val = p.a.val := by scalar_tac
      simp only [step_simps]
      have h1 := congrArg Prod.fst hinv
      rw [hkh] at h1
      exact h1
  · exact ⟨hkh, hidx, hinv⟩

@[step] theorem fors_pk_from_sig_spec {N : Usize} (p : _root_.slhdsa.params.Params) (hp : PN p N)
    (sig md : Slice U8) (seed : Array U8 N) (adrs : address.Adrs)
    (hsig : sig.length = p.k.val * (1 + p.a.val) * N.val) (hmd : md.length = (p.k.val*p.a.val+7)/8) :
    shake.fors.fors_pk_from_sig p sig md seed adrs ⦃ out => bytes out.val =
      Spec.forsPkFromSig (params p) (bytes sig.val) (bytes md.val) (bytes seed.val) (adrsS adrs) ⦄ := by
  have ha14 : p.a.val ≤ 14 := hp.valid.a_le
  have hapos : 1 ≤ p.a.val := hp.valid.a_pos
  have hk35 : p.k.val ≤ 35 := hp.valid.k_le
  unfold shake.fors.fors_pk_from_sig
  step as ⟨k, hk⟩
  have heq : k.val = p.k.val := by simp [hk]
  let* ⟨indices, hind, hlen, hbd⟩ ← base_2b_spec md p.a k (by omega) (by rw [heq, hmd]; omega)
  rw [heq] at hind hlen
  let* ⟨a, _, ha⟩ ← with_type_spec
  let* ⟨a1, ha1⟩ ← with_keypair_spec
  let* ⟨s, hs⟩ ← start_spec
  let x := bytes seed.val ++ (adrsS a1).bytes
  let f := forsRoot (params p) (bytes sig.val) (bytes seed.val) (adrsS adrs) (nats indices.val)
  have body : shake.fors.fors_pk_from_sig_loop0 p.a sig seed adrs.layer adrs.tree adrs.typ adrs.keypair
      adrs.word2 adrs.word3 indices s 0#usize ⦃ out => Absorbed out (x ++ (List.range p.k.val).flatMap f) ⦄ := by
    unfold shake.fors.fors_pk_from_sig_loop0
    apply loop.spec_decr_nat (measure := fun (r : shake256.Sponge × Usize) => p.k.val-r.2.val)
      (inv := fun r => r.2.val ≤ p.k.val ∧ Absorbed r.1 (x ++ (List.range r.2.val).flatMap f))
    · rintro ⟨s,i⟩ ⟨hi, inv⟩
      simp only at hi inv
      simp only [shake.fors.fors_pk_from_sig_loop0.body]
      spec_split
      · have hlt : i.val < indices.val.length := by scalar_tac
        have hltK : i.val < p.k.val := by scalar_tac
        have hcast : (UScalar.cast .U32 i).val = i.val := by
          simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt (show i.val < 4294967296 by omega)]
        have hspan : (i.val*(1+p.a.val)+1+p.a.val)*N.val ≤ sig.length := by
          rw [hsig]
          apply Nat.mul_le_mul_right
          have h := Nat.mul_le_mul_right (1+p.a.val) (show i.val+1 ≤ p.k.val by omega)
          rw [Nat.add_mul, Nat.one_mul] at h
          omega
        obtain ⟨hshift, hbound⟩ := fors_shl_arith p.a.val i.val ha14 (by omega)
        step as ⟨width, hw⟩
        step as ⟨stride, hstride⟩
        have hsval : stride.val = 1+p.a.val := by simp [hstride, hw]; omega
        have hmul := Nat.mul_le_mul (show i.val ≤ 35 by omega) (show stride.val ≤ 15 by omega)
        step as ⟨off, hoff⟩
        have hOff : off.val = i.val*(1+p.a.val) := by rw [hoff, hsval]
        simp only [try_from_u32_usize_ok i (by scalar_tac), result_expect_Ok, bind_ok]
        step as ⟨base, hbase⟩
        have hBase : base.val = i.val*2^p.a.val := by
          rw [hbase, hcast]; simpa [U32.size, U32.numBits] using hshift
        step with slice_get_usize_spec (alloc.vec.Vec.deref indices) i (by simp [Slice.length, alloc.vec.Vec.deref]; omega) as ⟨o_dig, o_dig_post⟩
        step with option_expect_some_spec _ _ o_dig_post as ⟨digit, hidx⟩
        have hDigit : digit.val < 2^p.a.val := by
          rw [hidx]; exact hbd _ (by simpa [alloc.vec.Vec.deref] using List.getElem_mem (l := (alloc.vec.Vec.deref indices).val) (n := i.val) (by simp [alloc.vec.Vec.deref]; omega))
        have hNat : (nats indices.val)[i.val]! = digit.val := by
          rw [fors_nats_getElem! _ _ hlt, hidx]
          simp [alloc.vec.Vec.deref, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
        step as ⟨o_idx, r_idx, ho_idx, hr_idx⟩
        step as ⟨idx, idx_eq⟩
        have hleaf : idx.val = base.val + digit.val := by rw [idx_eq, hr_idx]
        step as ⟨ad, had⟩
        step as ⟨ad1, had1⟩
        let* ⟨v, hv⟩ ← block_spec N sig off (by rw [hOff]; exact le_trans (Nat.mul_le_mul_right _ (by omega)) hspan)
        let* ⟨val, hval⟩ ← thash_spec
        let* ⟨root, hroot0⟩ ← fors_pk_from_sig_climb_spec p hp sig seed adrs off val idx 0#u32 i.val digit.val
          (bytes val.val) idx.val (by simpa [hOff] using hspan) (by omega) (by simp)
          (by simpa [hleaf, hBase]) (by simp)
        have hroot : bytes root.val = Spec.climb (params p) (bytes val.val) digit.val idx.val
            (((bytes sig.val).drop ((off.val + 1) * N.val)).take (p.a.val * N.val)) p.a.val
            (bytes seed.val) (adrsS adrs) := by
          rw [hroot0, climb_eq]
        simp only [lift, bind_ok]
        let* ⟨s', hs'⟩ ← append_spec s _ inv
        let* ⟨i', hnext⟩ ← Usize.add_spec
        refine ⟨by rw [hnext]; omega, ?_, by rw [hnext]; omega⟩
        rw [hnext, List.range_succ, List.flatMap_append]
        simpa only [x, f, forsRoot, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc,
          Array.val_to_slice, hroot, hval, hv, hOff, hleaf, hBase, hNat, had1, had, adrsS,
          Spec.F, Spec.block, show (0#u32).val = 0 by decide, params, paramsS_n, hp.n_eq, paramsS_a, bytes_take, bytes_drop, Nat.add_comm 1 p.a.val] using hs'
      · simp only [step_simps]
        have doneAt : i.val = p.k.val := by scalar_tac
        simpa only [doneAt] using inv
    · exact ⟨by simp, by simpa [x] using hs⟩
  let* ⟨s', hs'⟩ ← body
  have hpk : adrsS a1 = { (adrsS adrs).setTypeAndClear Spec.FORS_ROOTS with keypair := (adrsS adrs).keypair } := by
    simp [ha1, ha, adrsS, Spec.Adrs.setTypeAndClear, Spec.FORS_ROOTS]
  rw [forsPkFromSig_eq]
  change shake.hash.digest N s' ⦃ out => bytes out.val = Spec.shake256 ((bytes seed.val ++ _) ++
    (List.range p.k.val).flatMap (forsRoot (params p) _ _ _ (Spec.base2b (bytes md.val) p.a.val p.k.val))) (params p).n ⦄
  rw [← hind, ← hpk, show (params p).n = N.val from hp.n]
  exact digest_spec N s' _ hs'

end slhdsa.Shake

#print axioms slhdsa.Shake.fors_sign_spec
#print axioms slhdsa.Shake.fors_pk_from_sig_spec
