/-
BUFF (Beyond UnForgeability Features: Message Binding MBS, Conservative Exclusive
Ownership S-CEO, Destructive Exclusive Ownership S-DEO) transfer through FIPS 204
context-string domain separation for ML-DSA.
-/

module

public import Link.Params
public import Reduction.SufCma
public import Reduction.Upstream.SignatureAlg.GuardedBuff

public section

namespace MldsaSecurity.Reduction

open OracleComp OracleSpec ENNReal SignatureAlg MldsaSecurity.Link

/-- **BUFF Message Binding (MBS)** transfers tightly through FIPS 204 context encoding. -/
theorem fips204_guarded_mbs_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (fallback : PK × List UInt8 × List UInt8 × S)
    (adv : MessageBindingAdversary (fips204GuardedScheme alg)) :
    messageBindingAdvantage (ProbCompRuntime.rom hs) adv ≤
      messageBindingAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceMB alg fips204EncodeMessage fallback adv) :=
  Guarded.messageBindingAdvantage_le alg fips204EncodeMessage
    (fun _ _ _ h1 h2 => fips204EncodeMessage_injective h1 h2) fallback adv

/-- **BUFF Conservative Exclusive Ownership (S-CEO)** transfers tightly through FIPS 204
context encoding. -/
theorem fips204_guarded_sceo_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (fallback : List UInt8 × S)
    (adv : ExclusiveOwnershipAdversary (fips204GuardedScheme alg)) :
    conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceEO alg fips204EncodeMessage fallback adv) :=
  Guarded.conservativeExclusiveOwnershipAdvantage_le alg fips204EncodeMessage
    fallback adv

/-- **BUFF Destructive Exclusive Ownership (S-DEO)** transfers tightly through FIPS 204
context encoding. -/
theorem fips204_guarded_sdeo_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type}
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (fallback : List UInt8 × S)
    (adv : ExclusiveOwnershipAdversary (fips204GuardedScheme alg)) :
    destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceEO alg fips204EncodeMessage fallback adv) :=
  Guarded.destructiveExclusiveOwnershipAdvantage_le alg fips204EncodeMessage
    (fun _ _ _ h1 h2 => fips204EncodeMessage_injective h1 h2) fallback adv

end MldsaSecurity.Reduction
