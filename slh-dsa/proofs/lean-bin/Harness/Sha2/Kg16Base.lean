/-
Shared pieces for SHA2 `n = 16` key generation (`slh_keygen_internal_with::<Sha2, 16>`): the Rust
`Adrs` as memory cells, and the byte-level references the hash routines are proved against —
the pair block of `H`, one chain step of `chain_blocks_portable`, the message of `T_len`, and the
`Seed` bytes `seed_ctx` writes.
-/
import Harness.Sha2.Sha256FromBase
import Harness.Shake.Adrs
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Kg16
open Harness.Sha2.Sched Harness.Sha2.SF256

arm64_proof_prelude

/-- A Rust `Adrs` at `a`: `tree: u64` at 0, then the `u32`s `layer` (8), `typ` (12),
`keypair` (16), `word2` (20), `word3` (24). -/
abbrev Ad (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) :
    SepProp :=
  (a ↦₆₄ tree) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 16#64) ↦₃₂ kp) ∗
    ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3)

/-- `ADRSc` (22 bytes) of the Rust fields. -/
def adc (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) : List (BitVec 8) :=
  (Harness.Adrs.toSpec layer tree typ kp w2 w3).compress

/-- `Trunc_16` of the big-endian digest of a state. -/
def trunc16 (st : List (BitVec 32)) : List (BitVec 8) := (digest st).take 16

/-- `pair_block`: `ADRSc ‖ left ‖ right ‖ 0x80 ‖ 0⁷ ‖ be16(8 · 118)`. -/
def pairBlk (ac l r : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ l ++ r ++ [0x80#8] ++ List.replicate 7 0#8 ++ [0x03#8, 0xb0#8]

/-- `short_block` for a 16-byte message: `ADRSc ‖ m ‖ 0x80 ‖ 0²³ ‖ be16(8 · 102)`. -/
def shortBlk (ac m : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ m ++ [0x80#8] ++ List.replicate 23 0#8 ++ [0x03#8, 0x30#8]

/-- One step of `chain_blocks_portable::<16>`: write `t` big-endian into bytes 18..22, then
replace bytes 22..38 by `Trunc_16` of the compression of the block from `st`. -/
def cstep (st : List (BitVec 32)) (blk : List (BitVec 8)) (t : Nat) : List (BitVec 8) :=
  let b := blk.take 18 ++ Spec.toByte t 4 ++ blk.drop 22
  b.take 22 ++ trunc16 (Spec.SHA256.compress st b) ++ b.drop 38

/-- Steps `s, …, e - 1` on one block. -/
def citer (st : List (BitVec 32)) (blk : List (BitVec 8)) (s e : Nat) : List (BitVec 8) :=
  (List.range (e - s)).foldl (fun b j => cstep st b (s + j)) blk

/-- The `n` blocks of `bs` after `chain_blocks_portable::<16>(st, bs, start, end)`. -/
def chainOut (st : List (BitVec 32)) (bs : List (BitVec 8)) (startL endL : List (BitVec 32))
    (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun i =>
    citer st (Spec.SHA256.blockAt bs i) (startL.getD i 0#32).toNat (endL.getD i 0#32).toNat

/-- The message of `T_35` after the first block: `ADRSc ‖ v_0 ‖ … ‖ v_34`, `v_i` the bytes
22..38 of block `i`. -/
def valsMsg (ac bs : List (BitVec 8)) : List (BitVec 8) :=
  ac ++ (List.range 35).flatMap fun i => ((Spec.SHA256.blockAt bs i).drop 22).take 16

/-- The state after `PK.seed ‖ toByte(0, 48)`. -/
def seedSt (pkSeed : List (BitVec 8)) : List (BitVec 32) :=
  Spec.SHA256.compress Spec.SHA256.H0 (pkSeed ++ List.replicate 48 0#8)

/-- The 112 bytes of `Seed<16>`: `state512` (zero), `state`, `pk_seed`. -/
def seedBytes (pkSeed : List (BitVec 8)) : List (BitVec 8) :=
  List.replicate 64 0#8 ++ enc32 (seedSt pkSeed) ++ pkSeed

end Harness.Sha2.Kg16
