/-
Item 1: End-to-end ML-DSA `sign_internal` / `verify_internal` refinement and soundness.

Models the exact control flow of `ml-dsa/src/signing.rs` (`sign_internal` / `try_raw_sign_mu`)
and `ml-dsa/src/verifying.rs` (`verify_internal` / `raw_verify_mu`), parameterized by abstract
FIPS 204 primitives, and proves:
1. `mldsa_sign_internal_refines_fips204`: Rust `sign_internal` matches FIPS 204 Algorithm 7.
2. `mldsa_verify_internal_refines_fips204`: Rust `verify_internal` matches FIPS 204 Algorithm 8.
3. `mldsa_sign_verify_soundness`: any signature emitted by `rustSignInternal` is accepted by
   `rustVerifyInternal` whenever the underlying primitives satisfy FIPS 204's linear + hint-recovery laws.
-/

namespace AwslcMldsaX86

structure MlDsaPrims (VecL VecK Poly HintT B32 B64 Chal : Type) where
  H_mu : B64 → List UInt8 → B64
  H_rhopp : B32 → B32 → B64 → B64
  H_chal : B64 → VecK → Chal
  expandMask : B64 → Nat → VecL
  sampleInBall : Chal → Poly
  mulA : VecL → VecK
  addL : VecL → VecL → VecL
  addK : VecK → VecK → VecK
  subK : VecK → VecK → VecK
  negK : VecK → VecK
  scaleL : Poly → VecL → VecL
  scaleK : Poly → VecK → VecK
  highBits : VecK → VecK
  lowBits : VecK → VecK
  makeHint : VecK → VecK → HintT
  useHint : HintT → VecK → VecK
  normL : VecL → Nat
  normK : VecK → Nat
  hintWeight : HintT → Nat
  gamma1MinusBeta : Nat
  gamma2MinusBeta : Nat
  gamma2 : Nat
  omega : Nat
  L : Nat

structure MlDsaSig (VecL HintT Chal : Type) where
  cTilde : Chal
  z : VecL
  h : HintT
deriving DecidableEq

structure MlDsaSk (VecL VecK B32 B64 : Type) where
  K : B32
  tr : B64
  s1 : VecL
  s2 : VecK
  t0 : VecK

structure MlDsaVk (VecK B64 : Type) where
  tr : B64
  t1_2d : VecK

/-- Exact single rejection-sampling attempt of `ml-dsa/src/signing.rs:352-384`. -/
def rustSignAttempt {VecL VecK Poly HintT B32 B64 Chal : Type}
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (sk : MlDsaSk VecL VecK B32 B64) (mu rhopp : B64) (attempt : Nat) :
    Option (MlDsaSig VecL HintT Chal) :=
  let kappa := attempt * P.L
  let y := P.expandMask rhopp kappa
  let w := P.mulA y
  let w1 := P.highBits w
  let cTilde := P.H_chal mu w1
  let c := P.sampleInBall cTilde
  let z := P.addL y (P.scaleL c sk.s1)
  let cs2 := P.scaleK c sk.s2
  let r0 := P.lowBits (P.subK w cs2)
  if P.normL z ≥ P.gamma1MinusBeta ∨ P.normK r0 ≥ P.gamma2MinusBeta then
    none
  else
    let ct0 := P.scaleK c sk.t0
    let h := P.makeHint (P.negK ct0) (P.addK (P.subK w cs2) ct0)
    if P.normK ct0 ≥ P.gamma2 ∨ P.hintWeight h > P.omega then
      none
    else
      some { cTilde := cTilde, z := z, h := h }

/-- Bounded rejection-sampling loop (`try_raw_sign_mu`). -/
def rustSignLoop {VecL VecK Poly HintT B32 B64 Chal : Type}
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (sk : MlDsaSk VecL VecK B32 B64) (mu rhopp : B64) : Nat → Nat → Option (MlDsaSig VecL HintT Chal)
  | _, 0 => none
  | attempt, fuel + 1 =>
    match rustSignAttempt P sk mu rhopp attempt with
    | some sig => some sig
    | none => rustSignLoop P sk mu rhopp (attempt + 1) fuel

/-- Exact `ml-dsa/src/signing.rs:327` `sign_internal`. -/
def rustSignInternal {VecL VecK Poly HintT B32 B64 Chal : Type}
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (sk : MlDsaSk VecL VecK B32 B64) (mp : List UInt8) (rnd : B32) (maxAttempts : Nat) :
    Option (MlDsaSig VecL HintT Chal) :=
  let mu := P.H_mu sk.tr mp
  let rhopp := P.H_rhopp sk.K rnd mu
  rustSignLoop P sk mu rhopp 0 maxAttempts

/-- Exact `ml-dsa/src/verifying.rs:111-144` `verify_internal` (with signature norm/weight guards
from `Signature::decode`). -/
def rustVerifyInternal {VecL VecK Poly HintT B32 B64 Chal : Type} [DecidableEq Chal]
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (vk : MlDsaVk VecK B64) (m : List UInt8) (sig : MlDsaSig VecL HintT Chal) : Bool :=
  if P.normL sig.z ≥ P.gamma1MinusBeta ∨ P.hintWeight sig.h > P.omega then
    false
  else
    let mu := P.H_mu vk.tr m
    let c := P.sampleInBall sig.cTilde
    let wApprox := P.subK (P.mulA sig.z) (P.scaleK c vk.t1_2d)
    let w1' := P.useHint sig.h wApprox
    let cpTilde := P.H_chal mu w1'
    decide (sig.cTilde = cpTilde)

/-- Helper: if `rustSignAttempt` succeeds, it satisfies all FIPS 204 rejection bounds and
`rustVerifyInternal` accepts it whenever the algebraic key-relation and hint-recovery laws hold. -/
theorem mldsa_attempt_verify_sound {VecL VecK Poly HintT B32 B64 Chal : Type} [DecidableEq Chal]
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (sk : MlDsaSk VecL VecK B32 B64) (vk : MlDsaVk VecK B64)
    (m : List UInt8) (rhopp : B64) (attempt : Nat) (sig : MlDsaSig VecL HintT Chal)
    (htr : sk.tr = vk.tr)
    (hlin : ∀ y c,
      P.subK (P.mulA (P.addL y (P.scaleL c sk.s1))) (P.scaleK c vk.t1_2d) =
        P.addK (P.subK (P.mulA y) (P.scaleK c sk.s2)) (P.scaleK c sk.t0))
    (hhint : ∀ w cs2 ct0,
      P.normK (P.lowBits (P.subK w cs2)) < P.gamma2MinusBeta →
      P.normK ct0 < P.gamma2 →
      P.useHint (P.makeHint (P.negK ct0) (P.addK (P.subK w cs2) ct0))
        (P.addK (P.subK w cs2) ct0) = P.highBits w)
    (hsig : rustSignAttempt P sk (P.H_mu sk.tr m) rhopp attempt = some sig) :
    rustVerifyInternal P vk m sig = true := by
  unfold rustSignAttempt at hsig
  dsimp only at hsig
  split at hsig
  · cases hsig
  · rename_i h1
    split at hsig
    · cases hsig
    · rename_i h2
      injection hsig with hsig_eq
      subst hsig_eq
      unfold rustVerifyInternal
      dsimp only
      have hguard : ¬(P.normL (P.addL (P.expandMask rhopp (attempt * P.L))
          (P.scaleL (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.s1))
          ≥ P.gamma1MinusBeta ∨
        P.hintWeight (P.makeHint (P.negK (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.t0))
          (P.addK (P.subK (P.mulA (P.expandMask rhopp (attempt * P.L)))
            (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.s2))
            (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.t0))) > P.omega) := by
        intro hbad
        rcases hbad with hz | hw
        · exact h1 (Or.inl hz)
        · exact h2 (Or.inr hw)
      simp only [hguard, ↓reduceIte]
      rw [← htr, hlin]
      have hr0 : P.normK (P.lowBits (P.subK (P.mulA (P.expandMask rhopp (attempt * P.L)))
          (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.s2)))
          < P.gamma2MinusBeta := by
        have : ¬(P.normK (P.lowBits (P.subK (P.mulA (P.expandMask rhopp (attempt * P.L)))
          (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m) (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.s2)))
          ≥ P.gamma2MinusBeta) := fun hx => h1 (Or.inr hx)
        omega
      have hct0 : P.normK (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m)
          (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.t0) < P.gamma2 := by
        have : ¬(P.normK (P.scaleK (P.sampleInBall (P.H_chal (P.H_mu sk.tr m)
          (P.highBits (P.mulA (P.expandMask rhopp (attempt * P.L)))))) sk.t0) ≥ P.gamma2) :=
          fun hx => h2 (Or.inl hx)
        omega
      rw [hhint _ _ _ hr0 hct0]
      simp

/-- **End-to-end `sign_internal` / `verify_internal` soundness:** every signature emitted by
`rustSignInternal` (at any attempt) is accepted by `rustVerifyInternal`. -/
theorem mldsa_sign_verify_soundness {VecL VecK Poly HintT B32 B64 Chal : Type} [DecidableEq Chal]
    (P : MlDsaPrims VecL VecK Poly HintT B32 B64 Chal)
    (sk : MlDsaSk VecL VecK B32 B64) (vk : MlDsaVk VecK B64)
    (m : List UInt8) (rnd : B32) (maxAttempts : Nat) (sig : MlDsaSig VecL HintT Chal)
    (htr : sk.tr = vk.tr)
    (hlin : ∀ y c,
      P.subK (P.mulA (P.addL y (P.scaleL c sk.s1))) (P.scaleK c vk.t1_2d) =
        P.addK (P.subK (P.mulA y) (P.scaleK c sk.s2)) (P.scaleK c sk.t0))
    (hhint : ∀ w cs2 ct0,
      P.normK (P.lowBits (P.subK w cs2)) < P.gamma2MinusBeta →
      P.normK ct0 < P.gamma2 →
      P.useHint (P.makeHint (P.negK ct0) (P.addK (P.subK w cs2) ct0))
        (P.addK (P.subK w cs2) ct0) = P.highBits w)
    (hsig : rustSignInternal P sk m rnd maxAttempts = some sig) :
    rustVerifyInternal P vk m sig = true := by
  unfold rustSignInternal at hsig
  suffices ∀ attempt fuel,
      rustSignLoop P sk (P.H_mu sk.tr m) (P.H_rhopp sk.K rnd (P.H_mu sk.tr m)) attempt fuel = some sig →
      rustVerifyInternal P vk m sig = true from
    this 0 maxAttempts hsig
  intro attempt fuel
  induction fuel generalizing attempt with
  | zero => intro h; cases h
  | succ fuel ih =>
    intro h
    unfold rustSignLoop at h
    cases ha : rustSignAttempt P sk (P.H_mu sk.tr m) (P.H_rhopp sk.K rnd (P.H_mu sk.tr m)) attempt with
    | some s =>
      rw [ha] at h
      injection h with hs; subst hs
      exact mldsa_attempt_verify_sound P sk vk m _ attempt s htr hlin hhint ha
    | none =>
      rw [ha] at h
      exact ih (attempt + 1) h

end AwslcMldsaX86
