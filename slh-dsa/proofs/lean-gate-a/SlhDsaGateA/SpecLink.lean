import Spec.Fips205
import SlhDsaGateA.Params
import SlhDsaGateA.DecodeStrict
import SlhDsaGateA.BatchEqSingle
import SlhDsaGateA.VerifyAgrees

/-!
# SLH-DSA Gate A — Shared `proofs/Spec` Link

Connects all 12 `SlhDsaGateA` parameter sets, strict public-key and signature decoders,
and dispatched single/batch verifiers directly to the shared zero-dependency
`Spec.Fips205` package.
-/

namespace SlhDsaGateA

def HashFamily.toSpec : HashFamily → Spec.Fips205.HashFamily
  | .sha2 => .sha2
  | .shake => .shake

def ParamId.specParams : ParamId → Spec.Fips205.Params
  | .sha2_128s  => Spec.Fips205.sha2_128s
  | .sha2_128f  => Spec.Fips205.sha2_128f
  | .sha2_192s  => Spec.Fips205.sha2_192s
  | .sha2_192f  => Spec.Fips205.sha2_192f
  | .sha2_256s  => Spec.Fips205.sha2_256s
  | .sha2_256f  => Spec.Fips205.sha2_256f
  | .shake_128s => Spec.Fips205.shake_128s
  | .shake_128f => Spec.Fips205.shake_128f
  | .shake_192s => Spec.Fips205.shake_192s
  | .shake_192f => Spec.Fips205.shake_192f
  | .shake_256s => Spec.Fips205.shake_256s
  | .shake_256f => Spec.Fips205.shake_256f

/-- Exact field-for-field agreement between `SlhDsaGateA.Params` and `Spec.Fips205.Params`. -/
structure ParamsMatchesSpec (p : Params) (sp : Spec.Fips205.Params) : Prop where
  family_eq : p.family.toSpec = sp.family
  n_eq : p.n = sp.n
  h_eq : p.h = sp.h
  d_eq : p.d = sp.d
  hp_eq : p.hp = sp.hp
  a_eq : p.a = sp.a
  k_eq : p.k = sp.k
  lgw_eq : p.lgW = sp.lgw
  m_eq : p.m = sp.m
  w_eq : p.w = sp.w
  len1_eq : p.len1 = sp.len1
  len2_eq : p.len2 = sp.len2
  wotsLen_eq : p.wotsLen = sp.len
  mdBytes_eq : p.mdBytes = sp.mdBytes
  treeBytes_eq : p.treeBytes = sp.treeBytes
  leafBytes_eq : p.leafBytes = sp.leafBytes
  xmssSigBytes_eq : p.xmssSigBytes = sp.xmssSigBytes
  forsSigBytes_eq : p.forsSigBytes = sp.forsSigBytes
  pkBytes_eq : p.pkBytes = sp.pkBytes
  skBytes_eq : p.skBytes = sp.skBytes
  sigBytes_eq : p.sigBytes = sp.sigBytes

theorem params_match_spec_fips205 (id : ParamId) :
    ParamsMatchesSpec id.params id.specParams := by
  cases id <;> exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide,
     by decide, by decide, by decide, by decide⟩

theorem decodePk_eq_spec_fips205 (id : ParamId) (bs : Bytes) :
    (decodePk id.params bs).map (fun vk => (vk.pkSeed, vk.pkRoot)) =
    (Spec.Fips205.decodePk id.specParams bs).map (fun vk => (vk.pkSeed, vk.pkRoot)) := by
  have hm := params_match_spec_fips205 id
  unfold decodePk Spec.Fips205.decodePk
  by_cases hlen : bs.length = id.params.pkBytes
  · have hlen' : ¬ (bs.length ≠ id.specParams.pkBytes) := fun hne => hne (hlen.trans hm.pkBytes_eq)
    rw [dite_eq_left hlen, ite_eq_right hlen']
    simp only [Option.map_some, hm.n_eq]
  · have hlen' : bs.length ≠ id.specParams.pkBytes := fun heq => hlen (heq.trans hm.pkBytes_eq.symm)
    rw [dite_eq_right hlen, ite_eq_left hlen']
    rfl

private theorem exists_chunkExact (count size : Nat) (bs : Bytes) (hlen : bs.length = count * size) :
    ∃ chunks, chunkExact count size bs = some chunks := by
  have hs := (chunkExact_length_iff count size bs).mpr hlen
  cases hc : chunkExact count size bs with
  | none => rw [hc] at hs; cases hs
  | some chunks => exact ⟨chunks, rfl⟩

private theorem exists_forsMtSig_of_len (p : Params) (bs : Bytes) (hlen : bs.length = p.forsMtSigBytes) :
    ∃ mt : ForsMtSig p, encodeForsMtSig p mt = bs := by
  have hdrop : (bs.drop p.n).length = p.a * p.n := by
    rw [List.length_drop, hlen]
    unfold Params.forsMtSigBytes
    rw [Nat.add_mul, Nat.one_mul]
    omega
  obtain ⟨auth, hch⟩ := exists_chunkExact p.a p.n (bs.drop p.n) hdrop
  have hp := chunkExact_some_props p.a p.n (bs.drop p.n) auth hch
  have hsk : (bs.take p.n).length = p.n := by
    rw [List.length_take, hlen]
    unfold Params.forsMtSigBytes
    rw [Nat.add_mul, Nat.one_mul]
    omega
  refine ⟨⟨bs.take p.n, auth, hsk, hp.2.1, hp.2.2.1⟩, ?_⟩
  simp only [encodeForsMtSig, hp.2.2.2, List.take_append_drop]

private theorem exists_forsSig_of_len (p : Params) (bs : Bytes) (hlen : bs.length = p.forsSigBytes) :
    ∃ fs : ForsSignature p, encodeForsSig p fs = bs := by
  obtain ⟨chunks, hch⟩ := exists_chunkExact p.k p.forsMtSigBytes bs hlen
  have hp := chunkExact_some_props p.k p.forsMtSigBytes bs chunks hch
  have hlist : ∀ (cs : List Bytes), (∀ c ∈ cs, c.length = p.forsMtSigBytes) →
      ∃ ts : List (ForsMtSig p), ts.length = cs.length ∧ ts.map (encodeForsMtSig p) = cs := by
    intro cs hcs
    induction cs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons c rest ih =>
      obtain ⟨mt, hmt⟩ := exists_forsMtSig_of_len p c (hcs c (List.mem_cons_self ..))
      obtain ⟨ts, hlen_ts, hmap_ts⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      exact ⟨mt :: ts, by simp [hlen_ts], by simp [hmt, hmap_ts]⟩
  obtain ⟨trees, htl, htm⟩ := hlist chunks hp.2.2.1
  refine ⟨⟨trees, htl.trans hp.2.1⟩, ?_⟩
  unfold encodeForsSig
  rw [htm, hp.2.2.2]

private theorem exists_xmssSig_of_len (p : Params) (bs : Bytes) (hlen : bs.length = p.xmssSigBytes) :
    ∃ xs : XmssSig p, encodeXmssSig p xs = bs := by
  have htake : (bs.take p.wotsSigBytes).length = p.wotsLen * p.n := by
    rw [List.length_take, hlen]
    unfold Params.xmssSigBytes Params.wotsSigBytes
    omega
  have hdrop : (bs.drop p.wotsSigBytes).length = p.hp * p.n := by
    rw [List.length_drop, hlen]
    unfold Params.xmssSigBytes Params.xmssAuthBytes
    omega
  obtain ⟨chains, hwc⟩ := exists_chunkExact p.wotsLen p.n (bs.take p.wotsSigBytes) htake
  obtain ⟨auth, hac⟩ := exists_chunkExact p.hp p.n (bs.drop p.wotsSigBytes) hdrop
  have hwp := chunkExact_some_props p.wotsLen p.n (bs.take p.wotsSigBytes) chains hwc
  have hap := chunkExact_some_props p.hp p.n (bs.drop p.wotsSigBytes) auth hac
  let ws : WotsSig p := ⟨chains, hwp.2.1, hwp.2.2.1⟩
  refine ⟨⟨ws, auth, hap.2.1, hap.2.2.1⟩, ?_⟩
  simp only [encodeXmssSig, encodeWotsSig, ws, hwp.2.2.2, hap.2.2.2, List.take_append_drop]

private theorem exists_htSig_of_len (p : Params) (bs : Bytes) (hlen : bs.length = p.htSigBytes) :
    ∃ ht : HypertreeSig p, encodeHtSig p ht = bs := by
  obtain ⟨chunks, hch⟩ := exists_chunkExact p.d p.xmssSigBytes bs hlen
  have hp := chunkExact_some_props p.d p.xmssSigBytes bs chunks hch
  have hlist : ∀ (cs : List Bytes), (∀ c ∈ cs, c.length = p.xmssSigBytes) →
      ∃ ls : List (XmssSig p), ls.length = cs.length ∧ ls.map (encodeXmssSig p) = cs := by
    intro cs hcs
    induction cs with
    | nil => exact ⟨[], rfl, rfl⟩
    | cons c rest ih =>
      obtain ⟨xs, hxs⟩ := exists_xmssSig_of_len p c (hcs c (List.mem_cons_self ..))
      obtain ⟨ls, hlen_ls, hmap_ls⟩ := ih (fun x hx => hcs x (List.mem_cons_of_mem _ hx))
      exact ⟨xs :: ls, by simp [hlen_ls], by simp [hxs, hmap_ls]⟩
  obtain ⟨layers, hll, hlm⟩ := hlist chunks hp.2.2.1
  refine ⟨⟨layers, hll.trans hp.2.1⟩, ?_⟩
  unfold encodeHtSig
  rw [hlm, hp.2.2.2]

theorem decodeSig_eq_spec_fips205 (id : ParamId) (bs : Bytes) :
    (decodeSig id.params bs).map (fun s => (s.randomizer, encodeForsSig id.params s.forsSig, encodeHtSig id.params s.htSig)) =
    (Spec.Fips205.decodeSig id.specParams bs).map (fun s => (s.randomizer, s.forsSig, s.htSig)) := by
  have hm := params_match_spec_fips205 id
  by_cases hlen : bs.length = id.params.sigBytes
  · have hlen' : ¬ (bs.length ≠ id.specParams.sigBytes) := fun hne => hne (hlen.trans hm.sigBytes_eq)
    have hr : (bs.take id.params.n).length = id.params.n := by
      rw [List.length_take, hlen]; unfold Params.sigBytes; omega
    have hfl : ((bs.drop id.params.n).take id.params.forsSigBytes).length = id.params.forsSigBytes := by
      rw [List.length_take, List.length_drop, hlen]; unfold Params.sigBytes; omega
    have hhl : ((bs.drop id.params.n).drop id.params.forsSigBytes).length = id.params.htSigBytes := by
      rw [List.length_drop, List.length_drop, hlen]; unfold Params.sigBytes; omega
    obtain ⟨fs, hfs⟩ := exists_forsSig_of_len id.params _ hfl
    obtain ⟨ht, hht⟩ := exists_htSig_of_len id.params _ hhl
    let sig : Signature id.params := ⟨bs.take id.params.n, fs, ht, hr⟩
    have henc : encodeSig id.params sig = bs := by
      simp only [encodeSig, sig, hfs, hht, List.append_assoc, List.take_append_drop]
    have hdec : decodeSig id.params bs = some sig := by
      rw [← henc]; exact decodeSig_encodeSig id.params sig
    rw [hdec]
    unfold Spec.Fips205.decodeSig
    rw [ite_eq_right hlen']
    simp only [Option.map_some, sig, hfs, hht, hm.n_eq, hm.forsSigBytes_eq, List.drop_drop]
  · have hlen' : bs.length ≠ id.specParams.sigBytes := fun heq => hlen (heq.trans hm.sigBytes_eq.symm)
    have hnone : decodeSig id.params bs = none := (decode_sig_strict id).2.1 bs hlen
    rw [hnone]
    unfold Spec.Fips205.decodeSig
    rw [ite_eq_left hlen']
    rfl

theorem verify_agrees_spec_fips205
    (id : ParamId) (impls : BackendSuite id.params) (hsound : impls.Sound)
    (hScalarSpec : ∀ item, verifyWithBackend id impls .scalar item =
      Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes)
    (cpu : CpuProfile) (hcpu : cpu.Valid) (item : RawVerifyItem) :
    execVerifyDispatched id impls cpu item =
      .ok (Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes) := by
  rw [verify_agrees id impls hsound cpu hcpu item, hScalarSpec]

theorem verify_batch_agrees_spec_fips205
    (id : ParamId) (impls : BackendSuite id.params) (hsound : impls.Sound)
    (hScalarSpec : ∀ item, verifyWithBackend id impls .scalar item =
      Spec.Fips205.verify id.specParams item.pkBytes item.msg item.ctx item.sigBytes)
    (cpu : CpuProfile) (hcpu : cpu.Valid) (items : List RawVerifyItem) :
    execVerifyBatchDispatched id impls cpu items =
      .ok (items.map fun it => Spec.Fips205.verify id.specParams it.pkBytes it.msg it.ctx it.sigBytes) := by
  rw [verify_batch_agrees id impls hsound cpu hcpu items]
  congr 1
  apply List.map_congr_left
  intro it _
  exact hScalarSpec it

end SlhDsaGateA
