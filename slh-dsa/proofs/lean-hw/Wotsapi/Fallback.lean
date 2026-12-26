import Wotsapi.Top
import Chainx86.Top
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Wots.Api
open Wide

theorem chain_eq (N : Usize) (st : Array U32 8#usize) (blocks : Intel.Chain.Rows) (starts ends : Slice U32) :
    WotsApiRust.sha256.x86.chain_blocks N st blocks starts ends = hash.chain_blocks N st blocks starts ends := by
  by_cases bad : N.val > 32 ∨ starts.length < blocks.length ∨ ends.length < blocks.length
  · rw [show WotsApiRust.sha256.x86.chain_blocks N st blocks starts ends = _ from Dispatch.fallback_eq N st blocks starts ends bad]
    unfold hash.chain_blocks sha256.hw.chain_blocks sha256.hw.arm.available
    rcases bad with h|h|h
    · simp only [if_neg (show N ≠ 16#usize by scalar_tac),if_neg (show N ≠ 24#usize by scalar_tac),
        if_neg (show N ≠ 32#usize by scalar_tac),bind_ok,Bool.false_eq_true,ite_false]
      rfl
    · have short : starts.len < blocks.len := h
      split_ifs <;> simp_all [bind_ok]
    · have short : ends.len < blocks.len := h
      split_ifs <;> simp_all [bind_ok]
  push Not at bad
  obtain ⟨x,hx,lx,ex⟩ := spec_imp_exists (Dispatch.chains_spec N st blocks starts ends bad.1 bad.2.1 bad.2.2)
  obtain ⟨y,hy,ly,ey⟩ := spec_imp_exists (chain_blocks_spec N bad.1 st blocks starts ends bad.2.1 bad.2.2)
  unfold WotsApiRust.sha256.x86.chain_blocks
  rw [hx,hy]
  congr 1
  apply Slice.ext
  apply List.ext_getElem
  · exact lx.trans ly.symm
  · intro j hx hy
    have bound : j < blocks.length := lx ▸ hx
    apply Aeneas.Std.Array.ext
    rw [← getElem!_pos x.val j hx,← getElem!_pos y.val j hy]
    exact (bytes_inj _ _).mp ((ex j bound).trans (ey j bound).symm)

theorem fallback_fips {N : Usize} (p : params.Params) (hp : PN p N) (sig : Slice U8)
    (m : Array U8 N) (seed : WotsApiRust.hash.Seed N) (a : WotsApiRust.address.Adrs)
    (seedOK : SeedOk (coreSeed (WotsApiRust.wideSeed seed))) (cpu : GatherRust.avx512Available=false)
    (room : N.val*(2*N.val+3) ≤ sig.length) :
    WotsApiRust.wots.wots_pk_from_sig sig m seed a ⦃ r =>
      bytes r.val = Spec.wotsPkFromSig (paramsS p) (bytes sig.val) (bytes m.val) (bytes seed.pk_seed.val)
        (adrsS (coreAddress (WotsApiRust.wideAddress a))) ⦄ := by
  let ca := coreAddress (WotsApiRust.wideAddress a)
  unfold WotsApiRust.wots.wots_pk_from_sig WotsApiRust.backend.sha2_wots_recover_arm WotsApiRust.backend.sha2_wots_recover_x86
  simp only [bind_ok,WotsApiRust.sha256.x86.avx512_available,WotsX86Rust.sha256.x86.avx512_available,
    WotsX86Rust.sha256.x86.has_avx512.get,GatherRust.sha256.x86.avx512_available,cpu,Bool.false_eq_true,ite_false,WotsApiRust.hash.chain_blocks,WotsApiRust.backend.chain_blocks,chain_eq]
  have loopEq : WotsApiRust.wots.wots_pk_from_sig_loop N sig a = wots.wots_pk_from_sig_loop N sig ca := by
    funext l arr i
    unfold WotsApiRust.wots.wots_pk_from_sig_loop wots.wots_pk_from_sig_loop
    congr 1
    funext ⟨b,k⟩
    unfold WotsApiRust.wots.wots_pk_from_sig_loop.body wots.wots_pk_from_sig_loop.body
    simp only [WotsApiRust.address.Adrs.with_word2,address.Adrs.with_word2,lift,bind_ok]
    split <;> rfl
  rw [loopEq,show WotsApiRust.wots.wots_digits (N := N) = wots.wots_digits by with_unfolding_all rfl]
  have hN32 := hp.le32
  rw [show WotsApiRust.params.LEN2 = 3#usize by unfold WotsApiRust.params.LEN2; rfl]
  step as ⟨ i, i_post ⟩
  step as ⟨ len, len_post ⟩
  have hl : len.val = 2 * N.val + 3 := by rw [len_post, i_post]
  step with wots_digits_spec p hp m as ⟨ msg, msg_post, msg_len, msg_dig ⟩
  rcases hp.nok with w|w|w <;> simp only [w,bind_ok,ite_true]
  all_goals
    let* ⟨ blocks1, blocks1_post ⟩ ← wots_pk_from_sig_loop_spec N hN32 sig ca len (by omega)
      (hsig := by rw [hl]; exact room)
    have hb : blocks1.val.length = 67 := blocks1.property
    step as ⟨ s, tsb, s_post, tsb_post ⟩
    have hsl0 : len.val ≤ s.length := by simp [Slice.length, s_post, hb]; omega
    rw [slice_get_mut_range_some s 0#usize len (by rw [UScalar.le_equiv]; simp) hsl0]
    simp only [bind_ok, core.option.Option.expect_mut]
    let* ⟨ w1, w1_post, w1_post1 ⟩ ← U32.sub_spec
    · unfold WotsApiRust.params.W; decide
    step as ⟨ i1, i1_post ⟩
    step as ⟨ s2, s2_post ⟩
    step as ⟨ s3, s3_post, s3_post1 ⟩
    have hs3l : s3.val.length = len.val := by
      have := s3_post
      simp only [Slice.length, Slice.from_val, List.slice, List.length_take, List.length_drop, s_post, hb] at this
      omega
    have hcond : s3.length = len.val - (0#usize).val := by simp [Slice.length, hs3l]
    simp only [hcond, ite_true, WotsApiRust.address.Adrs.with_type, WotsApiRust.address.Adrs.with_keypair, bind_ok]
    step as ⟨ s4, s4_post ⟩
    have hs4l : s4.val.length = 67 := by
      rw [s4_post, Array.val_to_slice]; exact (tsb _).property
    have hs4 : len.val ≤ s4.length := by simp only [Slice.length, hs4l]; omega
    rw [slice_get_range_some s4 0#usize len (by rw [UScalar.le_equiv]; simp) hs4]
    simp only [bind_ok, core.option.Option.expect, ofOption]
    have hlen' : (List.slice 0 len.val s4.val).length = 2 * N.val + 3 := by
      simp [List.slice, hs4l]; omega
    have hbs : (Slice.from (List.slice (0#usize).val len.val s4.val) (by simp only [show (0#usize).val = 0 from rfl, hlen']; scalar_tac) : Slice (Array U8 64#usize)).length =
        2 * N.val + 3 := by simpa [Slice.length] using hlen'
    unfold WotsApiRust.hash.thash_values
    rw [thash_eq _ _ _ hp.nok hbs]
    step with thash_values_spec (paramsS p) hp.n hp.nok _ seedOK _ _ hbs as ⟨ r, r_post ⟩
    have addr : adrsS (coreAddress (WotsApiRust.wideAddress {a with typ := WotsApiRust.address.WOTS_PK, word2 := 0#u32,word3 := 0#u32})) =
        Spec.wotsPkAdrs (adrsS ca) := by unfold WotsApiRust.address.WOTS_PK; rfl
    have hi15 : i1 = 15#u32 := by rw [i1_post]; unfold WotsApiRust.params.W; decide
    simp only [Slice.from_val, Slice.length] at r_post
    rw [r_post, addr, Spec.wotsPkFromSig, hlen', ← hp.len,
      flatMap_lanes N.val _ _
        (fromSigStep (paramsS p) (bytes sig.val) (bytes seed.pk_seed.val) (adrsS ca) (nats msg.val)),
      msg_post]
    · rfl
    · intro j hj
      rw [hp.len] at hj
      have hd := digit_le msg _ msg_len msg_dig j hj
      have hblk : Spec.block (paramsS p) (bytes sig.val) j = ((bytes sig.val).drop (j * N.val)).take N.val := by
        rw [Spec.block, hp.n]
      have hbl : (((bytes sig.val).drop (j * N.val)).take N.val).length = N.val := by
        have h1 : N.val * (j + 1) ≤ N.val * (2 * N.val + 3) := Nat.mul_le_mul_left _ (by omega)
        have h2 : N.val * (j + 1) = j * N.val + N.val := by ring
        have h3 := room
        simp only [Slice.length] at h3
        simp; omega
      rw [blkVal, slice0_getElem! _ _ _ (by omega) (by omega), s4_post, Array.val_to_slice, tsb_post,
        Array.from_slice_val _ _ (by simp [s_post, hb])]
      simp only [Slice.from_val, show (0#usize).val = 0 from rfl]
      rw [setSlice0_getElem! _ _ _ (by rw [hs3l]; omega) (by simp [s_post, hb]; omega),
        s3_post1 j (by simp [Slice.length, s_post, hb]; omega)]
      simp only [Slice.from_val]
      rw [slice0_getElem! _ _ _ (by omega) (by simp [s_post, hb]; omega), s_post,
        s2_post, repeat_getElem! _ _ (by omega), hi15,
        show seed.state = (coreSeed (WotsApiRust.wideSeed seed)).state by rfl,
        lane_value p hp (coreSeed (WotsApiRust.wideSeed seed)) seedOK { adrsS ca with word2 := j } _ hbl _
          ⟨(adrsS ca).word3, blocks1_post j (by omega)⟩ _ (15#u32).val (by simpa using hd),
        fromSigStep, nats_getElem! msg.val j (by have := msg_len; simp only [alloc.vec.Vec.length] at this; omega),
        vec_deref_val, hblk, w_eq]
      rfl

theorem recover_fips {N : Usize} (p : params.Params) (hp : PN p N) (sig : Slice U8)
    (m : Array U8 N) (seed : WotsApiRust.hash.Seed N) (a : WotsApiRust.address.Adrs)
    (seedOK : SeedOk (coreSeed (WotsApiRust.wideSeed seed))) (room : N.val*(2*N.val+3) ≤ sig.length) :
    WotsApiRust.wots.wots_pk_from_sig sig m seed a ⦃ r =>
      bytes r.val = Spec.wotsPkFromSig (paramsS p) (bytes sig.val) (bytes m.val) (bytes seed.pk_seed.val)
        (adrsS (coreAddress (WotsApiRust.wideAddress a))) ⦄ := by
  cases cpu : GatherRust.avx512Available with
  | false => exact fallback_fips p hp sig m seed a seedOK cpu room
  | true => exact avx512_fips p hp sig m seed a seedOK cpu room

end slhdsa.X86.Wots.Api
