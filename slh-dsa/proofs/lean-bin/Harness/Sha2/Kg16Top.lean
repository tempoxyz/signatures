/-
`kg_ok_of`: `slh_keygen_internal::<Sha2, 16>` (0x229e64) meets `kgSpec` given `memset`/`memcpy`
and the leaf routines' contracts (`sk_blocks`, `chain_blocks_portable`, `thash_values`,
`thash_pair`); `seed_ctx` is discharged here. `kg_ok` discharges every assumption from the binary. `kgS_eq_spec` (Kg16Ref) identifies the written
keys with FIPS 205 `slh_keygen_internal`.
-/
import Harness.Sha2.Kg16Ok
import Harness.Sha2.Wots16Ok
import Harness.Sha2.Xmss16Node
import Harness.Sha2.SeedCtx16Ok
import Harness.Sha2.Chain16Spec
import Harness.Sha2.Chain16Ok
import Harness.Sha2.SkBlocks16Ok
import Harness.Sha2.ThashPair16Ok
import Harness.Sha2.ThashVals16Ok
import Harness.Sha2.SchedOk
import Harness.MemOpsProof
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg16Top
open Harness.Sha2.Kg16

theorem kg_ok_of (hms : MemsetOk) (hmc : MemcpyOk) (hch : Chain16.ChainOk) :
    subroutine_ok Harness.Text.textProg 0x229e64#64 kgSpec :=
  kg_main hmc (SeedCtx16.seed_ctx_ok hms hmc)
    (Xmss16.xmss_ok (Wots16.wots_main (SkBlocks16.skb_ok hms hmc (hch hms hmc)) (hch hms hmc)
      (ThashVals16.thash_vals_ok (Sched.sched_ok hms hmc) hms hmc))
      (ThashPair16.thash_pair_ok hms))

/-- With `memset`/`memcpy` discharged from the binary. -/
theorem kg_ok_of_chain (hch : Chain16.ChainOk) :
    subroutine_ok Harness.Text.textProg 0x229e64#64 kgSpec :=
  kg_ok_of Harness.MemOpsProof.memset_ok Harness.MemOpsProof.memcpy_ok hch

/-- `slh_keygen_internal::<Sha2, 16>` meets `kgSpec`, with no assumptions. -/
theorem kg_ok : subroutine_ok Harness.Text.textProg 0x229e64#64 kgSpec :=
  kg_ok_of_chain Chain16.chainOk

/-- The bytes `kgSpec` writes to `sk` and `pk` are FIPS 205 `slh_keygen_internal`'s. -/
theorem kg_out_eq_spec (p : Spec.Params) (hf : p.family = .sha2) (hn : p.n = 16) (hl : p.lgw = 4)
    (skSeed skPrf pkSeed : List (BitVec 8)) (hsk : skSeed.length = 16) (hpk : pkSeed.length = 16)
    (hd1 : 1 ≤ p.d) (hd : p.d < 2 ^ 32) (hhp : p.hp ≤ 32) :
    (skSeed ++ skPrf ++ pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp,
      pkSeed ++ kgRoot skSeed pkSeed (BitVec.ofNat 32 p.d) p.hp) =
      Spec.slhKeygenInternal p skSeed skPrf pkSeed :=
  kgS_eq_spec p hf hn hl skSeed skPrf pkSeed hsk hpk hd1 hd hhp

end Harness.Sha2.Kg16Top
