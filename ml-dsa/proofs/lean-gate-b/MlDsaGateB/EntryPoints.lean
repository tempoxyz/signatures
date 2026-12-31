import MlDsaExtractGateB.Entry
import MlDsaGateB.HintPack
import MlDsaGateB.SignCorrect
import Spec.Fips204

/-!
The open module's parameters are universally quantified. No laws about these
callees are required for the context-length check or the seed projection.
-/

namespace MlDsaGateB.EntryPoints

open Aeneas Aeneas.Std Result ml_dsa_gate_b_entry ml_dsa.signing
open Spec.Fips204

set_option linter.concreteInstances false

def asBytes (s : Slice U8) : Bytes := s.val.map (fun b => UInt8.ofNat b.val)

private theorem seq_ok {α β : Type} {m : Result α} {f : α → Result β} {y : β} :
    Aeneas.Std.bind m f = ok y ↔ ∃ x, m = ok x ∧ f x = ok y := by
  cases m with
  | ret x => simp
  | vis e k => simp
  | div => simp

private theorem clone_bytes {n : Usize} (x : Array U8 n) : Mono.ha_clone x = ok x := by
  have hl (l : List U8) : Mono.cloneListLen Mono.MonoClone.clone l = ok ⟨l, rfl⟩ := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [Mono.cloneListLen, show Mono.MonoClone.clone a = ok a from rfl, bind_ok, ih, bind_ok]
  unfold Mono.ha_clone
  change (do
    let r ← Mono.cloneListLen Mono.MonoClone.clone x.val
    ok (Array.from r.val (r.property.trans x.property))) = ok x
  rw [hl, bind_ok]
  simp

/-- Monomorphic calls use the dictionary-independent definition of step_by. -/
theorem step_by_specialization {S T : Type} (d : core.iter.traits.iterator.Iterator S T)
    (s : S) (stride : Usize) :
    core.iter.traits.iterator.Iterator.step_by.trait_default d s stride =
      core.iter.traits.iterator.Iterator.step_by.default s stride := rfl

theorem nonces44 : signing_nonces = ok ⟨⟨0#u16, 65532#u16, false⟩, 4#usize⟩ := by
  unfold signing_nonces typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [show 4#u16 - 1#u16 = ok 3#u16 from rfl,
    show core.num.U16.MAX - 3#u16 = ok 65532#u16 from rfl, bind_ok,
    core.ops.range.RangeInclusive.new, core.iter.traits.iterator.Iterator.step_by.default]
  rfl

theorem nonces65 : signing_nonces_1 = ok ⟨⟨0#u16, 65531#u16, false⟩, 5#usize⟩ := by
  unfold signing_nonces_1 typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_17.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [show 5#u16 - 1#u16 = ok 4#u16 from rfl,
    show core.num.U16.MAX - 4#u16 = ok 65531#u16 from rfl, bind_ok,
    core.ops.range.RangeInclusive.new, core.iter.traits.iterator.Iterator.step_by.default]
  rfl

theorem nonces87 : signing_nonces_2 = ok ⟨⟨0#u16, 65529#u16, false⟩, 7#usize⟩ := by
  unfold signing_nonces_2 typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.U16
    typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.USIZE
  simp only [show 7#u16 - 1#u16 = ok 6#u16 from rfl,
    show core.num.U16.MAX - 6#u16 = ok 65529#u16 from rfl, bind_ok,
    core.ops.range.RangeInclusive.new, core.iter.traits.iterator.Iterator.step_by.default]
  rfl

variable [cursor : Cursor] [calls : Callees]

local macro "seed_proof " fn:ident : tactic =>
  `(tactic| (
    intro xi sk hs
    unfold $fn at hs
    simp only [Mono.ha_as_slice, lift, bind_ok, clone_bytes,
      module_lattice.maybe_box.MaybeBox_1ArrayU832.new] at hs
    simp only [seq_ok, Prod.exists, uncurry_apply_pair, Result.ok.injEq] at hs
    repeat (rcases hs with ⟨_, hs⟩)
    rfl))

theorem seed44 : ∀ xi sk, SigningKeyMlDsa44.from_seed xi = ok sk → sk.seed.inner = xi := by
  seed_proof SigningKeyMlDsa44.from_seed

theorem seed65 : ∀ xi sk, SigningKey_1MlDsa65.from_seed xi = ok sk → sk.seed.inner = xi := by
  seed_proof SigningKey_1MlDsa65.from_seed

theorem seed87 : ∀ xi sk, SigningKey_2MlDsa87.from_seed xi = ok sk → sk.seed.inner = xi := by
  seed_proof SigningKey_2MlDsa87.from_seed

local macro "context_proof " fn:ident " via " publicFn:ident " and " rawFn:ident : tactic =>
  `(tactic| (
    intro sk msg ctx hc key fuel encode
    have hlen : Slice.len ctx > 255#usize := by
      change (Slice.len ctx).val > 255
      rw [Slice.len_val]; exact hc
    have hspec : (asBytes ctx).length > 255 := by simpa [asBytes] using hc
    have hnone : $fn sk msg ctx = ok none := by
      unfold $fn $publicFn $rawFn
      simp only [lift, bind_ok, hlen, ↓reduceIte, signature.error.Error.new,
        signature.error.Error.Insts.CoreDefaultDefault.default]
      rfl
    rw [hnone, signDeterministic, Spec.Fips204.sign]
    simp only [hspec, ↓reduceIte]
    change Aeneas.Std.bind (ok none) (fun r => ok (Option.map encode r)) = ok none
    rw [bind_ok]
    rfl))

theorem context44 : ∀ sk msg ctx, ctx.val.length > 255 → ∀ key fuel (encode : ml_dsa.Signature → Bytes),
    Option.map encode <$> ml_dsa_gate_b_entry.sign sk msg ctx =
      ok (signDeterministic mlDsa44 key (asBytes msg) (asBytes ctx) fuel) := by
  context_proof ml_dsa_gate_b_entry.sign via ExpandedSigningKeyMlDsa44.sign_deterministic and
    ExpandedSigningKeyMlDsa44.raw_sign_deterministic

theorem context65 : ∀ sk msg ctx, ctx.val.length > 255 → ∀ key fuel (encode : ml_dsa.Signature_1 → Bytes),
    Option.map encode <$> ml_dsa_gate_b_entry.sign65 sk msg ctx =
      ok (signDeterministic mlDsa65 key (asBytes msg) (asBytes ctx) fuel) := by
  context_proof ml_dsa_gate_b_entry.sign65 via ExpandedSigningKey_1MlDsa65.sign_deterministic and
    ExpandedSigningKey_1MlDsa65.raw_sign_deterministic

theorem context87 : ∀ sk msg ctx, ctx.val.length > 255 → ∀ key fuel (encode : ml_dsa.Signature_2 → Bytes),
    Option.map encode <$> ml_dsa_gate_b_entry.sign87 sk msg ctx =
      ok (signDeterministic mlDsa87 key (asBytes msg) (asBytes ctx) fuel) := by
  context_proof ml_dsa_gate_b_entry.sign87 via ExpandedSigningKey_2MlDsa87.sign_deterministic and
    ExpandedSigningKey_2MlDsa87.raw_sign_deterministic

/-- Fixed-size arrays interpreted as specification bytes, without re-encoding. -/
def octets {n : Usize} (a : Array U8 n) : Bytes := asBytes a.to_slice

def vec {n : Usize} (v : Array (Array U32 256#usize) n) : _root_.Array Spec.Ntt.Poly :=
  (v.val.map fun r => (r.val.map fun x => x.val).toArray).toArray

def matrix44 (m : ml_dsa.algebra.NttMatrix) : _root_.Array (_root_.Array Spec.Ntt.Poly) :=
  (m.val.map fun row => vec row.inner).toArray

/-- The secret-key format of the specification, projected from the typed key.
This is not a claim about a Rust byte encoder. -/
def skBytes44 (sk : ExpandedSigningKey) : Bytes :=
  encodeSk mlDsa44 (octets sk.rho) (octets sk.K) (octets sk.tr)
    (vec sk.s1) (vec sk.s2) (vec sk.t0)

open ml_dsa.crypto ml_dsa.crypto.ShakeStateShake136

/-- Outstanding SHAKE256 obligations. The relation records the absorbed input and
the number of output bytes read so far. Only the first 128 bytes are needed. -/
structure XofLaws (R : ShakeState → Bytes → Nat → Prop) : Prop where
  init : ∀ s, ShakeState.Insts.CoreDefaultDefault.default = ok s → R s [] 0
  update : ∀ s m t input, R s input 0 → absorb s m = ok t → R t (input ++ asBytes m) 0
  read32 : ∀ s out t input i, R s input i → i ≤ 96 → squeeze_new s = ok (out, t) →
    octets out = slice (Spec.Keccak.shake256 input 128) i 32 ∧ R t input (i+32)
  read64 : ∀ s out t input i, R s input i → i ≤ 64 → squeeze_new_1 s = ok (out, t) →
    octets out = slice (Spec.Keccak.shake256 input 128) i 64 ∧ R t input (i+64)
  digest : ∀ s out t input, R s input 0 → squeeze_new_1 s = ok (out, t) →
    octets out = Spec.Keccak.shake256 input 64

open module_lattice.algebra.Vector.Insts

/-- Both ML-DSA-44 vector dimensions are four. Rust's array types fix the
dimensions, but the extracted U32 representation does not enforce residues below q. -/
def Canon44 (v : _root_.Array Spec.Ntt.Poly) : Prop :=
  v.size = mlDsa44.k ∧ ∀ i, i < mlDsa44.k → PolyAlg.Canon v[i]!

omit cursor calls in
private theorem sampler_canon (v : _root_.Array Spec.Ntt.Poly)
    (hs : v.size = mlDsa44.k)
    (he : ∀ i, i < mlDsa44.k → v[i]!.size = 256 ∧
      Sampling.AllEntries (Sampling.EtaBounded mlDsa44.eta) v[i]!) : Canon44 v := by
  refine ⟨hs, fun i hi => ⟨(he i hi).1, fun j hj => ?_⟩⟩
  exact ((he i hi).2 j (by rw [(he i hi).1]; exact hj)).1

/-- The sampler contracts are only for the seed widths used by key generation.
Products require a sampled matrix and the transform of a canonical input;
the internal NTT layout need not equal the specification's layout. The encoder
only has to handle the ten-bit public coefficients produced by Power2Round. -/
structure Keygen44Laws : Prop where
  matrix : ∀ (rho : Array U8 32#usize) m, ml_dsa.sampling.expand_a rho.to_slice = ok m →
    expandA mlDsa44 (octets rho) = some (matrix44 m)
  privateVectors : ∀ (rhop : Array U8 64#usize) x y,
    ml_dsa.sampling.expand_s_pair rhop.to_slice .Two = ok (x, y) →
    expandS mlDsa44 (octets rhop) = some (vec x, vec y)
  product : ∀ (rho : Array U8 32#usize) x xhat m z,
    expandA mlDsa44 (octets rho) = some (matrix44 m) → Canon44 (vec x) →
    Module_latticeNttNtt.ntt x = ok xhat →
    ml_dsa.algebra.NttMatrixUInt_3UInt_4UInt_5UTermB1B0B0UInt_3UInt_4UInt_5UTermB1B0B0.mul_ntt_inverse m xhat = ok z →
    matVecInv mlDsa44 (matrix44 m) ((vec x).map Spec.Ntt.ntt) = vec z
  add : ∀ x y z, Canon44 (vec x) → Canon44 (vec y) → ml_dsa.algebra.add_assign x y = ok z →
    (_root_.Array.ofFn (n := mlDsa44.k) fun i =>
      Spec.Ntt.polyAdd (vec x)[i.val]! (vec y)[i.val]!) = vec z
  split : ∀ t hi lo, Canon44 (vec t) → Ml_dsaAlgebraAlgebraExt.power2round t = ok (hi, lo) →
    power2RoundVec (vec t) = (vec hi, vec lo)
  publicKey : ∀ rho hi pk, (∀ i j, i < mlDsa44.k → j < 256 → ((vec hi)[i]!)[j]! < 1024) →
    ml_dsa.verifying.VerifyingKeyMlDsa44.encode_internal rho hi = ok pk →
    encodePk mlDsa44 (octets rho) (vec hi) = octets pk

/-- Conditional composition of the actual generated key generator. No termination,
hash, sampler, vector, or public-key encoding obligation is discharged by this lemma. -/
theorem keygen44_of_components (R : ShakeState → Bytes → Nat → Prop)
    (hx : XofLaws R) (hc : Keygen44Laws) (xi : Array U8 32#usize) (sk : SigningKey)
    (hs : SigningKeyMlDsa44.from_seed xi = ok sk) :
    ∃ pk, keyGenInternal mlDsa44 (octets xi) = some (pk, skBytes44 sk.expanded_key.inner) ∧
      octets sk.expanded_key.inner.tr = Spec.Keccak.shake256 pk 64 := by
  unfold SigningKeyMlDsa44.from_seed at hs
  simp only [Mono.ha_as_slice, lift, bind_ok, clone_bytes,
    module_lattice.maybe_box.MaybeBoxExpandedSigningKeyMlDsa44.new,
    module_lattice.maybe_box.MaybeBox_1ArrayU832.new,
    typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U8,
    typenum.uint.UInt_4.Insts.Ml_dsaParamSamplingSize.ETA] at hs
  simp only [seq_ok, Prod.exists, uncurry_apply_pair, Result.ok.injEq] at hs
  obtain ⟨s, hs₀, s₁, hs₁, s₂, hs₂, s₃, hs₃, rho, t₁, hr, rhop, t₂, hrp, key, t₃, hk,
    m, hm, x, y, hxy, xhat, hxh, z, hz, t, ht, hi, lo, hl, pk, hpk, v, hu, tr, _, hv,
    yh, _, lh, _, rfl⟩ := hs
  have h₀ := hx.init _ hs₀
  have h₁ := hx.update _ _ _ _ h₀ hs₁
  have h₂ := hx.update _ _ _ _ h₁ hs₂
  have h₃ := hx.update _ _ _ _ h₂ hs₃
  have hseed : R s₃ (octets xi ++ [UInt8.ofNat mlDsa44.k, UInt8.ofNat mlDsa44.l]) 0 := by
    simpa [octets, asBytes, Array.to_slice, Array.make, mlDsa44] using h₃
  obtain ⟨hρ, h₄⟩ := hx.read32 _ _ _ _ _ hseed (by decide) hr
  obtain ⟨hρp, h₅⟩ := hx.read64 _ _ _ _ _ h₄ (by decide) hrp
  have hkey := (hx.read32 _ _ _ _ _ h₅ (by decide) hk).1
  have hp : R v (octets pk) 0 := by simpa [octets] using hx.update _ _ _ _ h₀ hu
  have htr := hx.digest _ _ _ _ hp hv
  have hm' : expandA mlDsa44 (octets rho) = some (matrix44 m) := hc.matrix rho m hm
  have hs' : expandS mlDsa44 (octets rhop) = some (vec x, vec y) := hc.privateVectors rhop x y hxy
  obtain ⟨hxlen, hylen, hxeta, hyeta⟩ :=
    Sampling.expandS_inv mlDsa44 (by decide) _ _ _ hs'
  have hxcanon := sampler_canon _ hxlen hxeta
  have hycanon := sampler_canon _ hylen hyeta
  have hproduct := hc.product rho x xhat m z hm' hxcanon hxh hz
  have hzcanon : Canon44 (vec z) := by
    rw [← hproduct]
    refine ⟨by simp [matVecInv], fun i h => ?_⟩
    rw [matVecInv, PolyAlg.getElem!_ofFn _ _ i h]
    exact SignCorrect.canon_invNtt _
  have hadd := hc.add z y t hzcanon hycanon ht
  have htcanon : Canon44 (vec t) := by
    rw [← hadd]
    refine ⟨by simp, fun i h => ?_⟩
    rw [PolyAlg.getElem!_ofFn _ _ i h]
    exact PolyAlg.canon_polyAdd _ _
  have hsplit := hc.split t hi lo htcanon hl
  have hhigh : ∀ i j, i < mlDsa44.k → j < 256 → ((vec hi)[i]!)[j]! < 1024 := by
    intro i j h₁ h₂
    have hhi : (power2RoundVec (vec t)).1 = vec hi := congrArg Prod.fst hsplit
    rw [← hhi]
    simp only [power2RoundVec]
    rw [PolyAlg.getElem!_map _ _ i (by rw [htcanon.1]; exact h₁),
        PolyAlg.getElem!_map _ _ j (by rw [(htcanon.2 i h₁).1]; exact h₂)]
    exact Spec.Rounding.power2Round_r1_lt _
  refine ⟨octets pk, ?_, htr⟩
  unfold keyGenInternal
  dsimp only
  change octets key = slice _ 96 32 at hkey
  change octets rhop = slice _ 32 64 at hρp
  rw [← hρ, ← hρp, ← hkey, hm', hs']
  dsimp only
  rw [hproduct, hadd, hsplit]
  dsimp only
  rw [hc.publicKey _ _ _ hhigh hpk, ← htr]
  rfl

/-- Compare a typed Rust signature using the specification encoder. -/
def sigBytes44 (sig : ml_dsa.Signature) : Bytes :=
  encodeSig mlDsa44 (octets sig.c_tilde) ((vec sig.z.inner).map fun r => r.map centeredModQ)
    (MlDsaGateB.HintPack.rows sig.h.inner)

abbrev Nonces := core.iter.adapters.step_by.StepBy (core.ops.range.RangeInclusive U16)
abbrev LoopState44 := Nonces × module_lattice.algebra.Vector × Option ml_dsa.sampling.MaskPool

open ControlFlow ExpandedSigningKeyMlDsa44

/-- The remaining simulation obligation is for a single generated attempt,
not for the entire rejection loop. The relation may depend on the nonce, the
cached polynomials and the previous contents of the scratch vector. -/
def Attempt44Law (sk : ExpandedSigningKey) (ss : ShakeState) (mu rho : Array U8 64#usize)
    (I : Nat → LoopState44 → Prop) : Prop :=
  ∀ k (s : LoopState44), I k s → k + mlDsa44.l ≤ 65536 →
    let step := try_raw_sign_mu_loop.body ss sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu rho s.1 s.2.1 s.2.2
    match signAttempt mlDsa44 (matrix44 sk.A_hat) ((vec sk.s1).map Spec.Ntt.ntt)
      ((vec sk.s2).map Spec.Ntt.ntt) ((vec sk.t0).map Spec.Ntt.ntt) (octets mu) (octets rho) k with
    | some bytes => ∃ sig, step = ok (done (.Ok sig)) ∧ sigBytes44 sig = bytes
    | none => ∃ next, step = ok (cont next) ∧ I (k + mlDsa44.l) next

/-- A bounded successful specification run determines the result of the
unbounded Lean loop under the one-attempt simulation law. -/
theorem loop44_of_attempts (sk : ExpandedSigningKey) (ss : ShakeState)
    (mu rho : Array U8 64#usize) (I : Nat → LoopState44 → Prop)
    (step : Attempt44Law sk ss mu rho I) (fuel k : Nat) (s : LoopState44)
    (hs : I k s) (hb : k + fuel * mlDsa44.l ≤ 65536) (b : Bytes)
    (h : signLoop mlDsa44 (matrix44 sk.A_hat) ((vec sk.s1).map Spec.Ntt.ntt)
      ((vec sk.s2).map Spec.Ntt.ntt) ((vec sk.t0).map Spec.Ntt.ntt)
      (octets mu) (octets rho) fuel k = some b) :
    ∃ sig, try_raw_sign_mu_loop ss s.1 sk.s1_hat sk.s2_hat sk.t0_hat sk.A_hat
      mu rho s.2.1 s.2.2 = ok (.Ok sig) ∧ sigBytes44 sig = b := by
  induction fuel generalizing k s with
  | zero => simp [signLoop] at h
  | succ fuel ih =>
    rw [Nat.succ_mul] at hb
    have hstep := step k s hs (by omega)
    rw [signLoop] at h
    dsimp only at hstep
    rcases s with ⟨iter, w, masks⟩
    unfold try_raw_sign_mu_loop
    rw [loop]
    split at h
    · rename_i b' he
      rw [he] at hstep
      obtain ⟨sig, hsig, hv⟩ := hstep
      refine ⟨sig, ?_, hv.trans (Option.some.inj h)⟩
      simp only [hsig, bind_ok]
    · rename_i he
      rw [he] at hstep
      obtain ⟨⟨it', w', pool'⟩, he', hI⟩ := hstep
      obtain ⟨sig, hr, hv⟩ := ih _ _ hI (by omega) h
      refine ⟨sig, ?_, hv⟩
      simp only [he', bind_ok]
      exact hr

/-- Local component obligations for one reachable ML-DSA-44 attempt. The
witnesses must be supplied by the lower-level implementations. This is a
collection of equations about their outputs, not a model of the Rust loop.
In particular, there is no premise about a returned signature, branch or
next control-flow value. -/
structure Attempt44Components (sk : ExpandedSigningKey) (ss : ShakeState)
    (mu rho : Array U8 64#usize) (I : Nat → LoopState44 → Prop) (k : Nat) (s : LoopState44) where
  nonce : U16
  nonce_eq : nonce.val = k
  it : Nonces
  advance : core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsIteratorIterator.next s.1 =
    ok (some nonce, it)
  pool : ml_dsa.sampling.MaskPool
  pooled : s.2.2 = some pool
  pool' : ml_dsa.sampling.MaskPool
  y : module_lattice.algebra.Vector
  masks : ml_dsa.sampling.MaskPoolUInt_86UInt_87UInt_88UInt_89UInt_81UInt_82UInt_83UInt_84UInt_85UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.next_vector pool rho.to_slice nonce = ok (y, pool')
  mask_eq : vec y = expandMask mlDsa44 (octets rho) nonce.val
  yHat : module_lattice.algebra.NttVector
  transform : Module_latticeNttNtt.ntt y = ok yHat
  w : module_lattice.algebra.Vector
  product : ml_dsa.algebra.NttMatrixUInt_3UInt_4UInt_5UTermB1B0B0UInt_3UInt_4UInt_5UTermB1B0B0.mul_ntt_inverse sk.A_hat yHat = ok w
  product_eq : vec w = matVecInv mlDsa44 (matrix44 sk.A_hat) ((vec y).map Spec.Ntt.ntt)
  hi : module_lattice.algebra.Vector
  lo : module_lattice.algebra.Vector
  split : ml_dsa.algebra.decompose s.2.1 w = ok (hi, lo)
  invariant : I (k + mlDsa44.l) (it, hi, some pool')
  high_eq : vec hi = highBitsVec mlDsa44 (vec w)
  enc : Array U8 768#usize
  encode : ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.encode_w1 hi = ok enc
  encode_eq : octets enc = w1Encode mlDsa44 (vec hi)
  a : ShakeState
  b : ShakeState
  t : ShakeState
  digest : Array U8 32#usize
  absorb_mu : absorb ss mu.to_slice = ok a
  absorb_w : absorb a enc.to_slice = ok b
  squeeze : squeeze_new b = ok (digest, t)
  digest_eq : octets digest = Spec.Keccak.shake256 (octets mu ++ octets enc) mlDsa44.lambdaBytes
  c : module_lattice.algebra.Polynomial
  ball : ml_dsa.sampling.sample_in_ball digest.to_slice ml_dsa.MlDsa44.Insts.Ml_dsaParamParameterSet.TAU = ok c
  ball_eq : sampleInBall (octets digest) mlDsa44.tau = some (c.val.map fun x => x.val).toArray
  chat : module_lattice.algebra.NttPolynomial
  transform_c : module_lattice.algebra.Polynomial.Insts.Module_latticeNttNtt.ntt c = ok chat
  ch : Spec.Ntt.Poly
  ch_eq : ch = Spec.Ntt.ntt (c.val.map fun x => x.val).toArray
  z : module_lattice.algebra.Vector
  response : steps.response y chat sk.s1_hat = ok z
  response_eq : vec z = _root_.Array.ofFn (n := mlDsa44.l) fun j =>
    Spec.Ntt.polyAdd (vec y)[j.val]! (scalarVecInv ch ((vec sk.s1).map Spec.Ntt.ntt))[j.val]!
  check_z : ml_dsa.algebra.norm_reaches z 130994#u32 =
    ok (!normLt (vec z) (mlDsa44.gamma1 - mlDsa44.beta))
  r : module_lattice.algebra.Vector
  low : steps.low_bits lo chat sk.s2_hat = ok r
  diff : _root_.Array Spec.Ntt.Poly
  diff_eq : diff = _root_.Array.ofFn (n := mlDsa44.k) fun i =>
    Spec.Ntt.polySub (vec w)[i.val]! (scalarVecInv ch ((vec sk.s2).map Spec.Ntt.ntt))[i.val]!
  check_r : ml_dsa.algebra.norm_reaches r 95154#u32 =
    ok (!intNormLt (lowBitsVec mlDsa44 diff) (mlDsa44.gamma2 - mlDsa44.beta))
  ct : module_lattice.algebra.Vector
  sum : module_lattice.algebra.Vector
  polys : steps.hint_polynomials r chat sk.t0_hat = ok (ct, sum)
  ct_eq : vec ct = scalarVecInv ch ((vec sk.t0).map Spec.Ntt.ntt)
  check_ct : ml_dsa.algebra.norm_reaches ct 95232#u32 = ok (!normLt (vec ct) mlDsa44.gamma2)
  h : ml_dsa.hint.Hint
  hint : ml_dsa.hint.HintMlDsa44.from_low_bits sum hi = ok h
  hint_eq : normLt (vec z) (mlDsa44.gamma1 - mlDsa44.beta) = true →
    intNormLt (lowBitsVec mlDsa44 diff) (mlDsa44.gamma2 - mlDsa44.beta) = true →
    normLt (vec ct) mlDsa44.gamma2 = true →
    MlDsaGateB.HintPack.rows h.inner = makeHintVec mlDsa44 ((vec ct).map fun p => p.map negModQ)
      (_root_.Array.ofFn (n := mlDsa44.k) fun i => Spec.Ntt.polyAdd diff[i.val]! (vec ct)[i.val]!)
  count : Usize
  weight : ml_dsa.hint.HintMlDsa44.hamming_weight h = ok count
  weight_eq : count.val = hintWeight (MlDsaGateB.HintPack.rows h.inner)

set_option maxHeartbeats 1200000 in
/-- The extracted attempt implements the two Spec guards by four
short-circuit checks, advancing the pool and nonce on every rejection. -/
theorem step44_of_components (sk : ExpandedSigningKey) (ss : ShakeState)
    (mu rho : Array U8 64#usize) (I : Nat → LoopState44 → Prop)
    (hc : ∀ k s, I k s → k + mlDsa44.l ≤ 65536 →
      Nonempty (Attempt44Components sk ss mu rho I k s)) :
    Attempt44Law sk ss mu rho I := by
  intro k s hi hb
  obtain ⟨e⟩ := hc k s hi hb
  have h39 : UScalar.cast .U32 39#usize = 39#u32 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
    change (39#usize).val % 2 ^ 32 = 39
    rw [show (39#usize).val = 39 by scalar_tac]
  have hβ : ml_dsa.param.ParameterSet.BETA.default = ok 78#u32 := by
    rw [ml_dsa.param.ParameterSet.BETA.default, ml_dsa.MlDsa44.Insts.Ml_dsaParamParameterSet.TAU,
      h39, lift, bind_ok]
    unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.U32
    rfl
  have hg1 : ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA =
      ok 130994#u32 := by
    rw [ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA, hβ, bind_ok]
    unfold typenum.uint.UInt_86.Insts.TypenumMarker_traitsUnsigned.U32
    rfl
  have hg2 : ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA2_MINUS_BETA =
      ok 95154#u32 := by
    rw [ml_dsa.MlDsa44.Insts.Ml_dsaParamSignatureParams.GAMMA2_MINUS_BETA, hβ, bind_ok]
    unfold typenum.uint.UInt_40.Insts.TypenumMarker_traitsUnsigned.U32
    rfl
  have hm := e.mask_eq.trans (congrArg (expandMask mlDsa44 (octets rho)) e.nonce_eq)
  dsimp only
  simp only [signAttempt, ← hm, ← e.product_eq, ← e.high_eq, ← e.encode_eq, ← e.digest_eq,
    e.ball_eq, ← e.ch_eq, ← e.response_eq, ← e.diff_eq, ← e.ct_eq]
  simp only [try_raw_sign_mu_loop.body, e.advance, e.pooled, e.masks, Mono.ha_as_slice, bind_ok,
    e.transform, e.product, e.split, e.encode, e.absorb_mu, e.absorb_w, e.squeeze, e.ball,
    e.transform_c, e.response, hg1, e.check_z, e.low, hg2, e.check_r, e.polys, e.hint,
    typenum.uint.UInt_40.Insts.TypenumMarker_traitsUnsigned.U32, e.check_ct, e.weight,
    typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.USIZE, module_lattice.maybe_box.MaybeBox_3VectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new, uncurry_apply_pair]
  have hw : e.count > 80#usize ↔ hintWeight (MlDsaGateB.HintPack.rows e.h.inner) > mlDsa44.omega := by
    change e.count.val > 80 ↔ _
    rw [e.weight_eq]
    rfl
  cases hz : normLt (vec e.z) (mlDsa44.gamma1 - mlDsa44.beta) with
  | false =>
    simp only [Bool.not_false, Bool.true_or, ↓reduceIte]
    exact ⟨_, rfl, e.invariant⟩
  | true =>
    cases hr : intNormLt (lowBitsVec mlDsa44 e.diff) (mlDsa44.gamma2 - mlDsa44.beta) with
    | false =>
      simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, e.invariant⟩
    | true =>
      cases ht : normLt (vec e.ct) mlDsa44.gamma2 with
      | false =>
        simp only [Bool.not_true, Bool.not_false, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte]
        exact ⟨_, rfl, e.invariant⟩
      | true =>
        rw [← e.hint_eq hz hr ht]
        simp only [Bool.not_true, Bool.false_or, Bool.false_eq_true, ↓reduceIte, hw, decide_eq_true_eq]
        by_cases ht' : hintWeight (MlDsaGateB.HintPack.rows e.h.inner) > mlDsa44.omega <;>
          simp only [ht', ↓reduceIte]
        · exact ⟨_, rfl, e.invariant⟩
        · exact ⟨_, rfl, rfl⟩

abbrev PartsIter := core.slice.iter.Iter (Slice U8)

/-- The missing SHAKE and slice-iterator laws needed for message framing.
No contract here mentions a call to a message builder. -/
structure MessageComponents where
  state : shake.Shake → Bytes → Prop
  rest : PartsIter → List (Slice U8) → Prop
  start : ∀ s, shake.Shake.Insts.CoreDefaultDefault.default = ok s → state s []
  update : ∀ s m t prefixBytes, state s prefixBytes →
    shake.Shake.Insts.DigestUpdate.update s m = ok t → state t (prefixBytes ++ asBytes m)
  digest : ∀ s r t (out : Array U8 64#usize) buf input, state s input →
    shake.Shake.Insts.DigestExtendableOutput.finalize_xof s = ok r →
    shake.ShakeReader.Insts.DigestXofReader.read r out.to_slice = ok (t, buf) →
    buf.val.length = (64#usize).val ∧ asBytes buf = Spec.Keccak.shake256 input 64
  beginIter : ∀ mp it, SharedSliceSharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter mp =
    ok it → rest it mp.val
  nil : ∀ it, rest it [] → ∃ it',
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next it = ok (none, it')
  cons : ∀ it m ms, rest it (m :: ms) → ∃ it',
    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next it = ok (some m, it') ∧
    rest it' ms

open ml_dsa.MuBuilder

private theorem absorb_parts (c : MessageComponents) (parts : List (Slice U8)) (it : PartsIter)
    (s t : shake.Shake) (input : Bytes) (hi : c.rest it parts) (hs : c.state s input)
    (h : message_loop it s = ok t) : c.state t (input ++ parts.flatMap asBytes) := by
  induction parts generalizing it s input with
  | nil =>
    obtain ⟨it', hn⟩ := c.nil _ hi
    unfold message_loop at h
    rw [loop] at h
    simp only [message_loop.body, hn, bind_ok, uncurry_apply_pair, Result.ok.injEq] at h
    subst t
    simpa using hs
  | cons m ms ih =>
    obtain ⟨it', hn, hr⟩ := c.cons _ _ _ hi
    unfold message_loop at h
    rw [loop] at h
    simp only [message_loop.body, hn, bind_ok, uncurry_apply_pair, seq_ok] at h
    obtain ⟨_, ⟨s', hup, he⟩, hrest⟩ := h
    cases Result.ok_injective he
    simpa [List.append_assoc] using ih _ _ _ hr (c.update _ _ _ _ hs hup) hrest

private theorem read_message (c : MessageComponents) (parts : Slice (Slice U8)) (s : shake.Shake)
    (input : Bytes) (hs : c.state s input) (mu : Array U8 64#usize)
    (h : ml_dsa.MuBuilder.message s parts = ok mu) :
    octets mu = Spec.Keccak.shake256 (input ++ parts.val.flatMap asBytes) 64 := by
  unfold ml_dsa.MuBuilder.message at h
  simp only [Mono.ha_as_mut_slice, Array.to_slice_mut, bind_ok, seq_ok, Prod.exists,
    uncurry_apply_pair, Result.ok.injEq] at h
  obtain ⟨it, hit, s', hloop, out, _, r, hf, t, buf, hd, rfl⟩ := h
  have hs' := absorb_parts c _ _ _ _ _ (c.beginIter _ _ hit) hs hloop
  obtain ⟨hlen, hv⟩ := c.digest _ _ _ out _ _ hs' hf hd
  simpa [octets, asBytes, Array.to_slice, Array.from_slice_val _ _ hlen] using hv

theorem internal_digest (c : MessageComponents) (tr : Slice U8) (parts : Slice (Slice U8))
    (mu : Array U8 64#usize) (h : ml_dsa.MuBuilder.internal tr parts = ok mu) :
    octets mu = Spec.Keccak.shake256 (asBytes tr ++ parts.val.flatMap asBytes) 64 := by
  change (do
    let s ← shake.Shake.Insts.CoreDefaultDefault.default
    let t ← shake.Shake.Insts.DigestUpdate.update s tr
    ml_dsa.MuBuilder.message t parts) = ok mu at h
  simp only [seq_ok] at h
  obtain ⟨s, hs, t, ht, h⟩ := h
  exact read_message c _ _ _ (c.update _ _ _ _ (c.start _ hs) ht) _ h

omit cursor calls in
private theorem truncate_ctx (ctx : Slice U8) (hl : ctx.val.length ≤ 255) :
    ∃ b, U8.Insts.Module_latticeTruncateTruncateUsize.truncate (Slice.len ctx) = ok b ∧
      b.val = ctx.val.length := by
  simp only [U8.Insts.Module_latticeTruncateTruncateUsize.truncate, lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  change ((Slice.len ctx).val &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).val) % 256 = _
  rw [core.convert.num.FromUsizeU8.from_val_eq, Slice.len_val]
  change (ctx.val.length &&& (2 ^ 8 - 1)) % 256 = _
  have hb : ctx.val.length < 256 := by omega
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hb]

theorem framed_digest (c : MessageComponents) (tr msg ctx : Slice U8) (mb : ml_dsa.MuBuilder)
    (mu : Array U8 64#usize) (hlen : ctx.val.length ≤ 255) (hn : ml_dsa.MuBuilder.new tr ctx = ok mb)
    (hm : ml_dsa.MuBuilder.message mb (Array.to_slice (Array.make 1#usize [msg])) = ok mu) :
    octets mu = Spec.Keccak.shake256
      (asBytes tr ++ ([0, UInt8.ofNat (asBytes ctx).length] ++ asBytes ctx ++ asBytes msg)) 64 := by
  obtain ⟨b, hb, he⟩ := truncate_ctx ctx hlen
  unfold ml_dsa.MuBuilder.new at hn
  simp only [hb, lift, bind_ok, core.slice.Slice.is_empty, seq_ok] at hn
  obtain ⟨s, hs, t, ht, u, hu, hv⟩ := hn
  have h₁ := c.update _ _ _ _ (c.update _ _ _ _ (c.start _ hs) ht) hu
  have h₂ : c.state mb (asBytes tr ++ [0, UInt8.ofNat (asBytes ctx).length] ++ asBytes ctx) := by
    split at hv
    · rename_i hempty
      have he' : ctx.val = [] := List.length_eq_zero_iff.mp (of_decide_eq_true hempty)
      cases Result.ok_injective hv
      simpa [asBytes, Array.make, Array.to_slice, he, he'] using h₁
    · simp only [seq_ok] at hv
      obtain ⟨_, h₃, h₄⟩ := hv
      cases Result.ok_injective h₄
      simpa [asBytes, Array.make, Array.to_slice, he] using c.update _ _ _ _ h₁ h₃
  simpa [Array.to_slice, Array.make, List.append_assoc] using read_message c _ _ _ h₂ _ hm

/-- The specification-side key view and per-attempt obligations of the signer.
The initial state must be related only for the actual nonce range and an empty
lookahead pool. No hypotheses here refer to a complete signing run. -/
structure Sign44Laws (sk : ExpandedSigningKey) : Prop where
  decode : decodeSk mlDsa44 (skBytes44 sk) =
    some (octets sk.rho, octets sk.K, octets sk.tr, vec sk.s1, vec sk.s2, vec sk.t0)
  matrix : expandA mlDsa44 (octets sk.rho) = some (matrix44 sk.A_hat)
  message : Nonempty MessageComponents
  attempts : ∀ ss mu rho sb it (w : module_lattice.algebra.Vector) (pool : ml_dsa.sampling.MaskPool),
    ShakeState.Insts.CoreDefaultDefault.default = ok ss →
    signing_nonces = ok sb →
    core.iter.adapters.step_by.StepBy.Insts.CoreIterTraitsCollectIntoIterator.into_iter sb = ok it →
    pool.head = 0#usize → pool.tail = 0#usize → pool.next_nonce = 0#u16 →
    ∃ I : Nat → LoopState44 → Prop, I 0 (it, w, some pool) ∧
      ∀ k s, I k s → k + mlDsa44.l ≤ 65536 →
        Nonempty (Attempt44Components sk ss mu rho I k s)

/-- Success agreement inside the nonce budget. The hypotheses require both a
successful specification result and a successful Rust return; this is not a
liveness claim. -/
private theorem raw44_agrees (sk : ExpandedSigningKey) (R : ShakeState → Bytes → Nat → Prop)
    (hx : XofLaws R) (hc : Sign44Laws sk) (mu : Array U8 64#usize) (rnd : Array U8 32#usize)
    (fuel : Nat) (hf : fuel * mlDsa44.l ≤ 65536) (sig : ml_dsa.Signature) (b : Bytes)
    (hr : try_raw_sign_mu sk mu rnd = ok (.Ok sig))
    (hs : signLoop mlDsa44 (matrix44 sk.A_hat) ((vec sk.s1).map Spec.Ntt.ntt)
      ((vec sk.s2).map Spec.Ntt.ntt) ((vec sk.t0).map Spec.Ntt.ntt)
      (octets mu) (Spec.Keccak.shake256 (octets sk.K ++ octets rnd ++ octets mu) 64)
      fuel 0 = some b) : sigBytes44 sig = b := by
  unfold try_raw_sign_mu at hr
  simp only [Mono.ha_as_slice, bind_ok, seq_ok, Prod.exists, uncurry_apply_pair,
    typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.USIZE, le_refl, ↓reduceIte,
    Result.ok.injEq] at hr
  obtain ⟨ss, h₀, x, h₁, y, h₂, z, h₃, rho, _, h₄, w, _, _, ⟨pool, hpool, rfl⟩,
    sb, hsb, it, hit, hlo⟩ := hr
  unfold ml_dsa.sampling.MaskPoolUInt_86UInt_87UInt_88UInt_89UInt_81UInt_82UInt_83UInt_84UInt_85UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.new at hpool
  simp only [seq_ok, Result.ok.injEq] at hpool
  obtain ⟨buf, _, rfl⟩ := hpool
  have hu := hx.update _ _ _ _ (hx.init _ h₀) h₁
  have hv := hx.update _ _ _ _ hu h₂
  have hw := hx.update _ _ _ _ hv h₃
  have he : octets rho = Spec.Keccak.shake256 (octets sk.K ++ octets rnd ++ octets mu) 64 := by
    simpa [octets] using hx.digest _ _ _ _ hw h₄
  rw [← he] at hs
  obtain ⟨I, hI, components⟩ := hc.attempts ss mu rho sb it w
    ⟨buf, 0#usize, 0#usize, 0#u16, ()⟩ h₀ hsb hit rfl rfl rfl
  have step := step44_of_components sk ss mu rho I components
  obtain ⟨sig', hr', hv'⟩ := loop44_of_attempts sk ss mu rho I step fuel 0 _ hI (by omega) b hs
  have hsig := Result.ok_injective (hlo.symm.trans hr')
  cases hsig
  exact hv'

theorem internal44_of_components (sk : ExpandedSigningKey) (R : ShakeState → Bytes → Nat → Prop)
    (hx : XofLaws R) (hc : Sign44Laws sk) (mp : Slice (Slice U8)) (rnd : Array U8 32#usize)
    (fuel : Nat) (hf : fuel * mlDsa44.l ≤ 65536) (sig : ml_dsa.Signature) (b : Bytes)
    (hr : ExpandedSigningKeyMlDsa44.sign_internal sk mp rnd = ok sig)
    (hs : signInternal mlDsa44 (skBytes44 sk) (mp.val.flatMap asBytes) (octets rnd) fuel = some b) :
    sigBytes44 sig = b := by
  unfold ExpandedSigningKeyMlDsa44.sign_internal raw_sign_mu at hr
  simp only [Mono.ha_as_slice, bind_ok, seq_ok] at hr
  obtain ⟨mu, hmu, r, hr, hret⟩ := hr
  cases r with
  | Err e => simp [Mono.result_expect] at hret
  | Ok actual =>
    simp only [Mono.result_expect, Result.ok.injEq] at hret
    subst actual
    unfold signInternal at hs
    rw [hc.decode] at hs
    dsimp only at hs
    rw [hc.matrix] at hs
    dsimp only at hs
    obtain ⟨c⟩ := hc.message
    have hμ := internal_digest c _ _ _ hmu
    change octets mu = Spec.Keccak.shake256 (octets sk.tr ++ mp.val.flatMap asBytes) 64 at hμ
    rw [← hμ] at hs
    exact raw44_agrees sk R hx hc mu rnd fuel hf sig b hr hs

theorem deterministic44_of_components (sk : ExpandedSigningKey)
    (R : ShakeState → Bytes → Nat → Prop) (hx : XofLaws R) (hc : Sign44Laws sk)
    (msg ctx : Slice U8) (fuel : Nat) (hf : fuel * mlDsa44.l ≤ 65536)
    (sig : ml_dsa.Signature) (b : Bytes)
    (hr : ExpandedSigningKeyMlDsa44.sign_deterministic sk msg ctx = ok (.Ok sig))
    (hs : signDeterministic mlDsa44 (skBytes44 sk) (asBytes msg) (asBytes ctx) fuel = some b) :
    sigBytes44 sig = b := by
  have hlen : ctx.val.length ≤ 255 := by
    by_contra! h
    have hh : (asBytes ctx).length > 255 := by simpa [asBytes] using h
    simp [signDeterministic, Spec.Fips204.sign, hh] at hs
  have hspec : ¬ (asBytes ctx).length > 255 := by simp [asBytes, hlen]
  have hctx : ¬Slice.len ctx > 255#usize := by
    change ¬(Slice.len ctx).val > 255
    rw [Slice.len_val]; exact Nat.not_lt.mpr hlen
  unfold ExpandedSigningKeyMlDsa44.sign_deterministic raw_sign_deterministic at hr
  simp only [lift, bind_ok, Mono.ha_as_slice, hctx, ↓reduceIte, Mono.ha_default,
    Mono.MonoDefault.default, seq_ok] at hr
  obtain ⟨mb, hmb, mu, hmu, hr⟩ := hr
  unfold signDeterministic Spec.Fips204.sign at hs
  simp only [hspec, ↓reduceIte, signInternal, hc.decode, hc.matrix] at hs
  have hz : octets (Array.repeat 32#usize 0#u8) = List.replicate 32 0 := by
    simp [octets, asBytes, Array.to_slice]
  obtain ⟨c⟩ := hc.message
  have hμ := framed_digest c _ msg _ _ _ hlen hmb hmu
  change octets mu = Spec.Keccak.shake256
    (octets sk.tr ++ ([0, UInt8.ofNat (asBytes ctx).length] ++ asBytes ctx ++ asBytes msg)) 64 at hμ
  rw [← hμ, ← hz] at hs
  exact raw44_agrees sk R hx hc mu _ fuel hf sig b hr hs

section
unseal Aeneas.Std.Result
omit cursor calls in
/-- A return of the generated loop comes from a completed iteration, even
when no termination measure or bound on the open callees is available. -/
private theorem loop_exit {α β : Type} (body : α → Result (ControlFlow α β)) (b : β) :
    ∀ s, loop body s = ok b → ∃ t, body t = ok (done b) := by
  refine loop.fixpoint_induct body
    (fun f => ∀ x, f x = ok b → ∃ t, body t = ok (done b)) ?_ ?_
  · apply Lean.Order.admissible_pi_apply
      (fun _ r => r = ok b → ∃ t, body t = ok (done b))
    intro _ c hc ih he
    exact ih (ok b) (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := c) (value := b) hc he) rfl
  · intro f ih x h
    obtain ⟨r, hr, hh⟩ := seq_ok.mp h
    cases r with
    | cont y => exact ih y hh
    | done z =>
      have hz : z = b := Result.ok_injective hh
      exact ⟨x, hz ▸ hr⟩

end

local macro "weight_proof " publicFn:ident rawFn:ident attempt:ident loopFn:ident
    body:ident box:ident cap:ident limit:term:max n:num : tactic =>
  `(tactic| (
    intro sk msg ctx sig hr
    unfold $publicFn $rawFn at hr
    simp only [lift, bind_ok] at hr
    split at hr
    · simp [seq_ok] at hr
    · unfold $attempt at hr
      simp only [Mono.ha_as_slice, bind_ok, seq_ok, Prod.exists,
        uncurry_apply_pair] at hr
      obtain ⟨_, _, mu, _, _, _, ss, _, _, _, _, _, _, _, rho, _, _, w, _, masks, _, _, _, it, _, h⟩ := hr
      unfold $loopFn at h
      obtain ⟨t, ht⟩ := loop_exit _ _ _ h
      rcases t with ⟨i, w', m⟩
      unfold $body at ht
      simp only [seq_ok, Prod.exists, uncurry_apply_pair] at ht
      obtain ⟨o, it, _, ht⟩ := ht
      cases o with
      | none => simp [seq_ok, Result.ok.injEq] at ht
      | some n =>
        simp only [seq_ok, Prod.exists, uncurry_apply_pair] at ht
        repeat (rcases ht with ⟨_, ht⟩)
        split at ht
        · simp at ht
        · simp only [seq_ok] at ht
          repeat (rcases ht with ⟨_, ht⟩)
          split at ht
          · simp at ht
          · simp only [seq_ok, Prod.exists, uncurry_apply_pair] at ht
            repeat (rcases ht with ⟨_, ht⟩)
            split at ht
            · simp at ht
            · obtain ⟨weight, hw, ht⟩ := seq_ok.mp ht
              split at ht
              · simp at ht
              · rename_i hle
                unfold $box at ht
                simp only [bind_ok, Result.ok.injEq,
                  ControlFlow.done.injEq, core.result.Result.Ok.injEq] at ht
                subst sig
                unfold $cap at hle
                change ¬($limit).val < weight.val at hle
                rw [show ($limit).val = $n by scalar_tac] at hle
                exact ⟨weight, hw, Nat.not_lt.mp hle⟩))

set_option maxHeartbeats 1400000 in
/-- No contract on the open calls is needed to show that the generated
signers check the weight of the very hint returned in the signature. -/
theorem weight44 : ∀ (sk : ExpandedSigningKey) (msg ctx : Slice U8) (sig : ml_dsa.Signature),
    ExpandedSigningKeyMlDsa44.sign_deterministic sk msg ctx = ok (.Ok sig) →
    ∃ weight, ml_dsa.hint.HintMlDsa44.hamming_weight sig.h = ok weight ∧
      weight.val ≤ mlDsa44.omega := by
  weight_proof ExpandedSigningKeyMlDsa44.sign_deterministic ExpandedSigningKeyMlDsa44.raw_sign_deterministic
    ExpandedSigningKeyMlDsa44.try_raw_sign_mu ExpandedSigningKeyMlDsa44.try_raw_sign_mu_loop
    ExpandedSigningKeyMlDsa44.try_raw_sign_mu_loop.body
    module_lattice.maybe_box.MaybeBox_3VectorBaseFieldUInt_3UInt_4UInt_5UTermB1B0B0UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new
    typenum.uint.UInt_73.Insts.TypenumMarker_traitsUnsigned.USIZE 80#usize 80

theorem signer_hint44 (sk : ExpandedSigningKey) (msg ctx : Slice U8) (sig : ml_dsa.Signature)
    (hr : ExpandedSigningKeyMlDsa44.sign_deterministic sk msg ctx = ok (.Ok sig))
    (hw : ∀ w, ml_dsa.hint.HintMlDsa44.hamming_weight sig.h = ok w →
      w.val = hintWeight (MlDsaGateB.HintPack.rows sig.h.inner)) :
    ∃ y, ml_dsa_extract_gate_b.ml_dsa.hint.HintMlDsa44.bit_pack ⟨sig.h.inner⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa44 (MlDsaGateB.HintPack.rows sig.h.inner) := by
  obtain ⟨w, he, hl⟩ := weight44 sk msg ctx sig hr
  exact MlDsaGateB.HintPack.pack44 _ ((hw _ he) ▸ hl)

set_option maxHeartbeats 1400000 in
theorem weight65 : ∀ (sk : ExpandedSigningKey_1) (msg ctx : Slice U8) (sig : ml_dsa.Signature_1),
    ExpandedSigningKey_1MlDsa65.sign_deterministic sk msg ctx = ok (.Ok sig) →
    ∃ weight, ml_dsa.hint.Hint_1MlDsa65.hamming_weight sig.h = ok weight ∧
      weight.val ≤ mlDsa65.omega := by
  weight_proof ExpandedSigningKey_1MlDsa65.sign_deterministic ExpandedSigningKey_1MlDsa65.raw_sign_deterministic
    ExpandedSigningKey_1MlDsa65.try_raw_sign_mu ExpandedSigningKey_1MlDsa65.try_raw_sign_mu_loop
    ExpandedSigningKey_1MlDsa65.try_raw_sign_mu_loop.body
    module_lattice.maybe_box.MaybeBox_6Vector_1BaseFieldUInt_17UInt_4UInt_5UTermB1B0B1UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new
    typenum.uint.UInt_101.Insts.TypenumMarker_traitsUnsigned.USIZE 55#usize 55

theorem signer_hint65 (sk : ExpandedSigningKey_1) (msg ctx : Slice U8) (sig : ml_dsa.Signature_1)
    (hr : ExpandedSigningKey_1MlDsa65.sign_deterministic sk msg ctx = ok (.Ok sig))
    (hw : ∀ w, ml_dsa.hint.Hint_1MlDsa65.hamming_weight sig.h = ok w →
      w.val = hintWeight (MlDsaGateB.HintPack.rows sig.h.inner)) :
    ∃ y, ml_dsa_extract_gate_b.ml_dsa.hint.Hint_1MlDsa65.bit_pack ⟨sig.h.inner⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa65 (MlDsaGateB.HintPack.rows sig.h.inner) := by
  obtain ⟨w, he, hl⟩ := weight65 sk msg ctx sig hr
  exact MlDsaGateB.HintPack.pack65 _ ((hw _ he) ▸ hl)

set_option maxHeartbeats 1400000 in
theorem weight87 : ∀ (sk : ExpandedSigningKey_2) (msg ctx : Slice U8) (sig : ml_dsa.Signature_2),
    ExpandedSigningKey_2MlDsa87.sign_deterministic sk msg ctx = ok (.Ok sig) →
    ∃ weight, ml_dsa.hint.Hint_2MlDsa87.hamming_weight sig.h = ok weight ∧
      weight.val ≤ mlDsa87.omega := by
  weight_proof ExpandedSigningKey_2MlDsa87.sign_deterministic ExpandedSigningKey_2MlDsa87.raw_sign_deterministic
    ExpandedSigningKey_2MlDsa87.try_raw_sign_mu ExpandedSigningKey_2MlDsa87.try_raw_sign_mu_loop
    ExpandedSigningKey_2MlDsa87.try_raw_sign_mu_loop.body
    module_lattice.maybe_box.MaybeBox_9Vector_3BaseFieldUInt_28UInt_19UInt_5UTermB1B1B1UInt_6UInt_7UInt_8UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new
    typenum.uint.UInt_102.Insts.TypenumMarker_traitsUnsigned.USIZE 75#usize 75

theorem signer_hint87 (sk : ExpandedSigningKey_2) (msg ctx : Slice U8) (sig : ml_dsa.Signature_2)
    (hr : ExpandedSigningKey_2MlDsa87.sign_deterministic sk msg ctx = ok (.Ok sig))
    (hw : ∀ w, ml_dsa.hint.Hint_2MlDsa87.hamming_weight sig.h = ok w →
      w.val = hintWeight (MlDsaGateB.HintPack.rows sig.h.inner)) :
    ∃ y, ml_dsa_extract_gate_b.ml_dsa.hint.Hint_2MlDsa87.bit_pack ⟨sig.h.inner⟩ = ok y ∧
      y.val.map (fun b => UInt8.ofNat b.val) = hintBitPack mlDsa87 (MlDsaGateB.HintPack.rows sig.h.inner) := by
  obtain ⟨w, he, hl⟩ := weight87 sk msg ctx sig hr
  exact MlDsaGateB.HintPack.pack87 _ ((hw _ he) ▸ hl)

end MlDsaGateB.EntryPoints
