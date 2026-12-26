import Reduction.MultiUserTight
import Reduction.Bytes

/-!
# The tight multi-user bound on byte strings

`suf_mu_tight` (`Reduction/MultiUserTight.lean`) is stated for the typed `n`-key game
`muAlg (realAlg …) n`. This file moves it to byte strings, as `Reduction/Bytes.lean` does for one
key:

* `Coded.View.mu`: if `balg` is `alg` seen through encodings (`Coded.View alg balg`), then
  `muAlg balg n` is `muAlg alg n` seen through the same encodings, applied to each user;
* `slhdsa_bytes_suf_mu_tight`: every strong forger against `n` users of the byte-level scheme
  `bytesAlg` (FIPS 205 Alg. 18–20 on byte strings) has advantage at most the bound of
  `suf_mu_tight` at the typed forger `Coded.reduceS … S`, which makes one signing query per signing
  query of `S`.

It also evaluates the seed-collision term for uniform seeds: `seedColl_uniform_le`,
`seedColl n ≤ C(n, 2) / |PkSeed|`; at SLH-DSA-SHA2-128s, `≤ 2^-65` for up to `2^32` users
(`seedColl_128s_le`). `slhdsa_bytes_suf_mu_tight_128s` is the byte-level bound at that set.

Not here:

* The ITSR term at concrete query counts. The single-user value (`Ideal/ComposeItsr.lean`) is for
  the lazy adversary `Lazy.bItsrL`; `bItsrMU` samples every user's full table, so its query count is
  not that of a realistic adversary, and a lazy `bItsrMU` is still to be written.
* The external pure interface (message and context) for `n` keys: `MultiUserExternal.lean`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace Coded

variable {M PK SK S PKb SKb Sb : Type}
variable {alg : SignatureAlg ProbComp M PK SK S} {balg : SignatureAlg ProbComp M PKb SKb Sb}

theorem genKeys_view (v : View alg balg) :
    ∀ n : ℕ, MultiUser.genKeys balg n =
      List.map (fun ks => (v.encPk ks.1, v.encSk ks.2)) <$> MultiUser.genKeys alg n
  | 0 => by simp [MultiUser.genKeys]
  | k + 1 => by
    simp only [MultiUser.genKeys, v.keygen_eq, genKeys_view v k, map_bind, bind_map_left,
      map_pure, List.map_cons]

/-- **`n` users of a view are a view of `n` users**: keys are encoded user by user, a signature
`some σ` is encoded as `some (encS σ)`, and `none` (the answer for a missing user) as itself. -/
noncomputable def View.mu (v : View alg balg) (n : ℕ) :
    View (MultiUser.muAlg alg n) (MultiUser.muAlg balg n) where
  encPk pks := pks.map v.encPk
  encSk keys := keys.map fun ks => (v.encPk ks.1, v.encSk ks.2)
  encS s := s.map v.encS
  decS
    | none => some none
    | some sb => (v.decS sb).map some
  keygen_eq := by
    simp only [MultiUser.muAlg, genKeys_view v n, bind_map_left, map_bind, map_pure,
      List.map_map]
    rfl
  sign_eq pks keys im := by
    simp only [MultiUser.muAlg, List.getElem?_map]
    rcases keys[im.1]? with _ | ⟨pk, sk⟩
    · simp
    · simp only [Option.map_some, v.sign_eq, Functor.map_map, Option.map_some]
  verify_eq pks im sb := by
    simp only [MultiUser.muAlg, List.getElem?_map]
    rcases pks[im.1]? with _ | pk <;> rcases sb with _ | b
    · rfl
    · simp only [Option.map_none]
      cases v.decS b <;> rfl
    · rfl
    · simp only [Option.map_some, v.verify_eq]
      cases v.decS b <;> rfl
  canonical sb s h := by
    rcases sb with _ | b
    · cases h; rfl
    · rcases hb : v.decS b with _ | s'
      · simp [hb] at h
      · simp only [hb, Option.map_some, Option.some.injEq] at h
        subst h
        simp [v.canonical b s' hb]

end Coded

namespace MultiUser

section Bytes

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {codec : CoreWireCodec vp.params prims.core}
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims codec optRand pkSeedDist) in
/-- A strong forger against `n` users of the byte-level scheme. -/
abbrev BytesMUForger (n : ℕ) : Type :=
  SignatureAlg.StrongUnforgeableAdversary (muAlg (bytesAlg vp prims codec optRand pkSeedDist) n)

/-- The typed `n`-user forger built from a byte-level one: one typed signing query per byte-level
signing query, the answer encoded; the output signature parsed. -/
noncomputable def bytesToTypedMU {n : ℕ} (S : BytesMUForger vp prims codec optRand pkSeedDist n) :
    MUForger vp prims optRand pkSeedDist n :=
  Coded.reduceS ((bytesView vp prims codec optRand pkSeedDist).mu n) none S

/-- **The tight multi-user SUF-CMA bound on byte strings (FIPS 205 Alg. 18–20).** -/
theorem slhdsa_bytes_suf_mu_tight (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (S : BytesMUForger vp prims codec optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n (bytesToTypedMU S)) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU (bytesToTypedMU S)))))) :=
  (Coded.strongUnforgeableAdvantage_le _ _ S).trans (suf_mu_tight hS n _)

/-- **Resources of `bytesToTypedMU`**: at most as many signing queries as `S`. -/
theorem bytesToTypedMU_queryBound {n : ℕ} (S : BytesMUForger vp prims codec optRand pkSeedDist n)
    (qs : ℕ) (h : ∀ pks, IsQueryBoundP (S.main pks) (fun i => i.isRight = true) qs) :
    ∀ pks, IsQueryBoundP ((bytesToTypedMU S).main pks) (fun i => i.isRight = true) qs :=
  fun pks => Coded.reduceS_queryBound _ _ S qs pks (h _)

end Bytes

/-! ## The seed-collision term for uniform seeds -/

section SeedColl

variable {T : Type} [DecidableEq T] [Fintype T] [SampleableType T]

/-- **Uniform seeds**: two of `n` uniform draws from `T` are equal with probability at most
`C(n, 2) / |T|`. -/
theorem seedColl_uniform_le (n : ℕ) :
    seedColl ($ᵗ T) n ≤ (n.choose 2 : ℕ) * ((Fintype.card T : ℝ≥0∞))⁻¹ := by
  refine seedColl_le _ _ (fun s => ?_) n
  have e : (($ᵗ T : ProbComp T) >>= fun y => pure (decide (y = s))) =
      (fun a => decide (a = s)) <$> ($ᵗ T : ProbComp T) := by
    rw [map_eq_bind_pure_comp]; rfl
  let _ : MeasurableSpace T := ⊤
  rw [prTrue, e, evalDist_map_apply_of_discrete _ _ (MeasurableSet.of_discrete)]
  have : (fun a => decide (a = s)) ⁻¹' {true} = {s} := by ext a; simp
  rw [this, SampleableType.evalDist_uniformSample_singleton]

end SeedColl

/-! ## SLH-DSA-SHA2-128s -/

section Inst128s

instance instFintypePkSeed128s : Fintype Link.prims.PkSeed :=
  inferInstanceAs (Fintype (Vector UInt8 16))

instance instInhabitedPkSeed128s : Inhabited Link.prims.PkSeed := ⟨Vector.replicate 16 0⟩

/-- `PK.seed` of SLH-DSA-SHA2-128s has `2^128` values. -/
theorem card_pkSeed_128s : Fintype.card Link.prims.PkSeed = 2 ^ 128 := by
  show Fintype.card (Vector UInt8 16) = _
  rw [Fintype.card_congr (arrayVectorEquivFin UInt8 16), Fintype.card_fun, Fintype.card_fin,
    ← FinEnum.card_eq_fintypeCard]
  rfl

/-- With uniform 16-byte seeds, `n ≤ 2^32` users share a `PK.seed` with probability `≤ 2^-65`. -/
theorem seedColl_128s_le (n : ℕ) (hn : n ≤ 2 ^ 32) :
    seedColl ($ᵗ Link.prims.PkSeed) n ≤ ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
  refine (seedColl_uniform_le n).trans ?_
  rw [card_pkSeed_128s]
  have hc : n.choose 2 ≤ 2 ^ 63 := by
    calc n.choose 2 ≤ n * n / 2 := by
          rw [Nat.choose_two_right]; exact Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      _ ≤ 2 ^ 32 * 2 ^ 32 / 2 := Nat.div_le_div_right (Nat.mul_le_mul hn hn)
      _ = 2 ^ 63 := by norm_num
  calc ((n.choose 2 : ℕ) : ℝ≥0∞) * ((((2 ^ 128 : ℕ)) : ℝ≥0∞))⁻¹
      ≤ ((2 ^ 63 : ℕ) : ℝ≥0∞) * ((((2 ^ 128 : ℕ)) : ℝ≥0∞))⁻¹ := by gcongr
    _ = ((2 : ℝ≥0∞) ^ 65)⁻¹ := by
      rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, show (2 : ℝ≥0∞) ^ 128 = 2 ^ 63 * 2 ^ 65 by rw [← pow_add],
        ENNReal.mul_inv (Or.inl (by positivity)) (Or.inl (by simp)), ← mul_assoc,
        ENNReal.mul_inv_cancel (by positivity) (by simp), one_mul]

/-- **The tight multi-user bound for SLH-DSA-SHA2-128s on byte strings**, with uniform seeds. -/
theorem slhdsa_bytes_suf_mu_tight_128s
    (optRand : PublicKeyCore Link.prims.core → ProbComp Link.prims.Y) (n : ℕ) [NeZero n]
    (S : BytesMUForger Link.vp Link.prims codec128s optRand ($ᵗ Link.prims.PkSeed) n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      (listPrf (skPrf Link.vp Link.prims) n).prfAdvantage (bMU n (bytesToTypedMU S)) +
        (listPrf (msgPrf Link.vp Link.prims) n).prfAdvantage (bMsgMU n (bytesToTypedMU S)) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n (bytesToTypedMU S)) +
            seedColl ($ᵗ Link.prims.PkSeed) n) +
          advantage (bOpenPreMU n (bytesToTypedMU S)) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := $ᵗ Link.prims.PkSeed) n (bytesToTypedMU S)) +
          (((Link.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
            (SM_DT_PRE_Advantage (rPreMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S))) +
              SM_DT_TCR_Advantage (rTcrMU Link.prims n ($ᵗ Link.prims.PkSeed)
                (bWotsMU (bytesToTypedMU S)))))) :=
  slhdsa_bytes_suf_mu_tight structural_128s n S

end Inst128s

end MultiUser

end Reduction
