/-
SUF-CMA transfer through FIPS 204 context-string domain separation
(`M' = 0x00 || len(ctx) || ctx || msg`), built on the generic `Guarded` layer.
-/

module

public import Link.Params
public import Reduction.Upstream.SignatureAlg.Guarded

public section

namespace MldsaSecurity.Reduction

open OracleComp OracleSpec ENNReal SignatureAlg MldsaSecurity.Link

/-- Context-guarded ML-DSA signature scheme wrapping any byte-message ML-DSA core
with FIPS 204's `0x00 || len(ctx) || ctx || msg` domain separation. -/
@[expose] def fips204GuardedScheme {ι : Type} {spec : OracleSpec ι} {PK SK S : Type}
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg (OracleComp spec) (List UInt8) PK SK S) :
    SignatureAlg (OracleComp spec) (List UInt8 × List UInt8) PK SK (Except String S) :=
  Guarded.scheme alg fips204EncodeMessage

/-- **SUF-CMA transfer through FIPS 204 context encoding in the ROM.**
Any SUF-CMA adversary against the context-guarded scheme reduces tightly (loss 0, exact
query budget preserved) to a SUF-CMA adversary against the underlying byte-message core. -/
theorem fips204_guarded_suf_cma_le {ιh : Type} {hs : OracleSpec ιh}
    [DecidableEq ιh] [∀ i, DecidableEq (hs.Domain i)]
    [∀ i, Fintype (hs.Range i)] [∀ i, SampleableType (hs.Range i)]
    {PK SK S : Type} [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg (OracleComp (unifSpec + hs)) (List UInt8) PK SK S)
    (adv : StrongUnforgeableAdversary (fips204GuardedScheme alg)) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom hs) adv ≤
      strongUnforgeableAdvantage (ProbCompRuntime.rom hs)
        (Guarded.reduceS alg fips204EncodeMessage adv) :=
  Guarded.strongUnforgeableAdvantage_le alg fips204EncodeMessage
    fips204EncodeMessage_injective adv

end MldsaSecurity.Reduction
