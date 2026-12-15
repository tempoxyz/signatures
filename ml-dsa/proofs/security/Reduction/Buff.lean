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
    [DecidableEq ιh] [∀ i, DecidableEq (hs.Domain i)]
    [∀ i, Fintype (hs.Range i)] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type} [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (adv : Buff.MbsAdversary (fips204GuardedScheme alg)) :
    Buff.messageBindingAdvantage (ProbCompRuntime.rom hs) adv ≤
      Buff.messageBindingAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceMbs alg fips204EncodeMessage adv) :=
  Guarded.messageBindingAdvantage_le alg fips204EncodeMessage
    fips204EncodeMessage_injective adv

/-- **BUFF Conservative Exclusive Ownership (S-CEO)** transfers tightly through FIPS 204
context encoding. -/
theorem fips204_guarded_sceo_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, DecidableEq (hs.Domain i)]
    [∀ i, Fintype (hs.Range i)] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type} [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (adv : Buff.SceoAdversary (fips204GuardedScheme alg)) :
    Buff.conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      Buff.conservativeExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceSceo alg fips204EncodeMessage adv) :=
  Guarded.conservativeExclusiveOwnershipAdvantage_le alg fips204EncodeMessage
    fips204EncodeMessage_injective adv

/-- **BUFF Destructive Exclusive Ownership (S-DEO)** transfers tightly through FIPS 204
context encoding. -/
theorem fips204_guarded_sdeo_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, DecidableEq (hs.Domain i)]
    [∀ i, Fintype (hs.Range i)] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type} [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (adv : Buff.SdeoAdversary (fips204GuardedScheme alg)) :
    Buff.destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs) adv ≤
      Buff.destructiveExclusiveOwnershipAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceSdeo alg fips204EncodeMessage adv) :=
  Guarded.destructiveExclusiveOwnershipAdvantage_le alg fips204EncodeMessage
    fips204EncodeMessage_injective adv

end MldsaSecurity.Reduction
