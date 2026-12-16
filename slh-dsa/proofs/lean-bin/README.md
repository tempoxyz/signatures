# lean-bin: machine-code proofs on the pinned Linux AArch64 binary

> **Pinned `rust-pq` AArch64 baseline**: `bin/keccak-driver.elf` (`sha256 8a20c03b...`) and `bin/slhdsa-harness.elf` (`sha256 ae89adf4...`) are checked-in reference AArch64 ELFs compiled from the external `rust-pq` (`slhdsa`) crate, NOT the in-repo RustCrypto `slh-dsa` crate. `./check.sh` verifies the Lean 4 proofs against those checked-in ELFs; rebuilding them from source requires an external `rust-pq` checkout at `../rust`.

Phase 1 of the binary-verification proposal. The first target is the Keccak-f[1600]
permutation, `slhdsa::shake256::permute`, as compiled into a static
`aarch64-unknown-linux-musl` release binary.

The model is DeepMind's `arm64-semantics` (Apache-2.0), pinned by commit in
`lakefile.toml`. It replaces the angr/VEX lifter and z3 for this function: there is no
Python, SMT solver or lifter in the trust base here.

## What is checked today

`KeccakBin.Proof.permute_ok : Contract.PermuteOk` is proved, and `#print axioms` on it shows
only `propext`, `Classical.choice` and `Quot.sound`. `./check.sh` enforces that, and also
rejects `sorry`, `admit`, `native_decide`, `bv_decide` and new `axiom`/`opaque` declarations.

| File | What the kernel checks |
|---|---|
| `KeccakBin/Ref.lean` | FIPS 202 Keccak-f[1600] (θ ρ π χ ι), plus a known-answer test on the zero state. Also has `round_getD_i`: each lane of one round written out, proved by unfolding. |
| `KeccakBin/Code.lean` | The ELF is pinned by SHA-256 (`file_bytes%`). `permuteCode_eq_elf`: the 244 words proved about are the ELF's bytes at file offset `0x1e624`. All 244 words decode (`gen_concrete_fetches`), and `permuteProg_hasCode` holds. |
| `KeccakBin/Concrete.lean` | Runs the ISA model on those words from three input states and compares with `keccakF`. These are test runs, not part of the proof. |
| `KeccakBin/Rot.lean` | Rotation normal form: `rotl` through `^^^`, `&&&`, `~~~` and nested rotations, plus the stepper's `setWidth 64 ((x ++ x) >>> r)` |
| `KeccakBin/Round.lean` | `round_step`: the 152-instruction loop body takes lanes `L`, held in the header layout, to `Ref.round L rc[k]` in the same layout, and advances the counter |
| `KeccakBin/Loop.lean` | `loop`: induction over the rounds left; the read-only RC table is focused at cell `k` each round |
| `KeccakBin/Prologue.lean` | `prologue`: 46 instructions from entry to the loop header. Opens the frame, spills `x19..x28` and `lr`, and loads and rotates the 25 lanes. |
| `KeccakBin/Epilogue.lean` | `epilogue`: 46 instructions from loop exit through `ret`. Rotates back, stores the lanes, and restores registers and `sp`. |
| `KeccakBin/Contract.lean` | The statement `PermuteOk` (below), kept apart from the proof |
| `KeccakBin/Proof.lean` | `permute_ok`: composes the pieces above. Converts the list and `stackFrameAt` assertions to cells and back, shows `keccakF = 24 rounds`, and discharges the AAPCS64 obligations. |

## Top-level statement

```lean
def permuteSpec : Spec (BitVec 64 × List (BitVec 64)) where
  pre := fun (p, L) s0 =>
    ⌜s0.readReg64 .x0 = p ∧ L.length = 25⌝ ∗
    (p ↦₆₄* L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90
  post := fun (p, L) s0 _ =>
    (p ↦₆₄* Ref.keccakF L) ∗ (rcBase ↦₆₄ᵣ* Ref.rc) ∗ stackFrameAt s0.sp 0x90

def PermuteOk : Prop := subroutine_ok permuteProg permuteBase permuteSpec
theorem permute_ok : PermuteOk
```

`subroutine_ok` is arm64-semantics' total-correctness, framed AAPCS64 triple. The theorem gives
all of the following:

- The function returns to `lr` with `sp` restored.
- `x19..x28`, `fp` and `d8..d15` are preserved.
- Memory outside the assertions is unchanged.
- The 25 lanes at `x0` become `keccakF L`.

## How the proof goes

At the loop header `+0xb8`, lane `i` is held as `rotl lane (64 - OFF[i])`, with `OFF` the
offsets in `rust/src/shake256/oriented.rs`. The lane sits in one of 24 registers, or in
`[sp+56]` for lane 9. The frame also holds:

- `[sp]`: the state pointer
- `[sp+40]`: the counter `8k`
- `[sp+48]`: the saved `lr`
- `[sp+64..0x90)`: the callee-saved spills

The layout was recovered by running the model. Each entry is `lane:location`:

```
0:x5   1:x6   2:x18  3:x12  4:x21  5:x1   6:x17  7:x16  8:x22  9:[sp+56]
10:x10 11:x14 12:x4  13:x2  14:x9  15:x24 16:x23 17:x20 18:x7  19:x3
20:x27 21:x26 22:x25 23:x28 24:x19
```

Each piece is stepped with ProofLib's `wp_sym_steps`. The per-lane equalities are closed by
pushing rotations to the leaves (`Rot.lean`), then `ac_rfl` over `^^^`/`&&&`. No SMT or
bit-blasting is involved.

No arm64-semantics lemma proved with `bv_decide` (for example `ProofLib/Lemmas.lean`'s
`bitvec_zero_sub_64`) is reachable: such a lemma would add `Lean.ofReduceBool` to the axiom
list, and the audit would fail.

## Rebuilding

```sh
./build-elf.sh   # rebuilds bin/keccak-driver.elf and checks the pinned hash
lake build       # fetches arm64-semantics at the pinned commit, then checks everything
```

The binary rebuilds byte-identically from a different checkout path with rustc 1.97.1.
Toolchain: `driver/rust-toolchain.toml`.

## The SLH-DSA harness executable

The second target is a whole program: `bin/slhdsa-harness.elf`, a freestanding Linux AArch64
executable around the `slhdsa` crate (`elf-harness/`, rustc 1.98.1, `aarch64-unknown-none`). It
reads `op ‖ set ‖ payload` on stdin and writes the key pair, signature or verdict to stdout. It
uses no libc, std or allocator crate. The only code outside `slhdsa` and `core`/`alloc` is:

- `_start` and three syscalls (`read`, `write`, `exit_group`);
- a bump allocator;
- musl 1.2.5's `memcpy`, `memset` and `memcmp`, linked unmodified from rustc 1.98.1's bundled
  `libc.a` (`elf-harness/build.rs`). arm64-semantics' `VerifiedLibraries.Musl` proves these
  exact words (`memcpySymWords`, `memsetWordsSym`, `memcmpLibcaWords`).

`./build-harness.sh` rebuilds it and checks the pinned hash. `./test-harness.py` runs the pinned
ELF on arm64 Linux (Docker) against a host build of the crate, on all 12 parameter sets.

`finish_ok` is the first composed proof: it uses `permute_ok` at both call sites.

All harness proofs are stated over one `Program`, the ELF's whole `.text`
(`Harness/Text.lean`, generated by `gen/text_lean.py`), so one function's contract can be used
at another's call site.

| File | What the kernel checks |
|---|---|
| `Harness/Text.lean` | `textCode_eq_elf`: the program's bytes are the ELF's `.text`. `textProg_hasWords`: a function's words sit at their address when they are a slice of `textWords`. |
| `Harness/Slice.lean` | The general slice lemma behind `textProg_hasWords`. |
| `Harness/Permute/*` | `permute_ok` (generated by `gen/permute_lean.py` from `gen/discover.py`'s layout): the harness's `permute` computes `keccakF`. `keccakF_spec` links it to `Spec.Keccak.permute`. |
| `Harness/Sponge/Ref.lean` | `finishRef_eq_spec`: list-level padding and squeeze equal `Spec.Keccak.finalize`/`squeeze`. |
| `Harness/Sponge/Code.lean` | `Sponge::finish`'s fetches and `hasCode` (generated by `gen/fn_code.py`). |
| `Harness/Sponge/Finish.lean` | `finish_ok`: `Sponge::finish` pads, calls `permute` (its contract, not its code), and squeezes: `out` ends up holding `finishRef L pos n`, for every output length. The squeeze loop is proved by induction on the bytes left, including the re-permutation every 136 bytes. |
| `Harness/Keep.lean` | `KeepRegs`: the callee-saved registers a piece of code leaves alone, so loop counters can change while the rest are kept. |
| `Harness/MemOps.lean` | `memset`/`memcpy` at their call sites, by ProofLib's standard contracts (`MemsetOk`, `MemcpyOk`). These are hypotheses until `VerifiedLibraries.Musl`, which proves them, builds here. |
| `Harness/Shake/Adrs.lean` | The 32-byte address. `bytesOf_eq`: the words the inlined NEON code stores are `Spec.Adrs.bytes`. `tables_eq_elf`: its five shift-count tables are the ELF's `.rodata`. `neon_cell` proves each stored word bit by bit, after unrolling the model's lane loops. |
| `Harness/Shake/Start16Loops.lean` | Generated by `gen/absorb_lean.py`, which has one template for every inlined `Sponge::absorb` loop. `seed_loop` and `adrs_loop`: `start::<16>` absorbs `PK.seed` and then the address, as `absorbL`, with a permutation every 136 bytes. |
| `Harness/Shake/Start16*.lean` | `neon`: the address block. `mid`: the body from zero lanes to `absorbL (zero, 0) (seed ++ Adrs.bytes)`. `pro`/`epi`: the prologue, with the `memset` call, and the epilogue, with the `memcpy` call. `start16_ok`: given `MemsetOk` and `MemcpyOk`, `start::<16>` meets `start16Spec` and fills the output sponge with `absorbL (zero, 0) (PK.seed ++ ADRS.bytes)`. |
| `Harness/Shake/Start{24,32}*.lean` | Generated by `gen/start_lean.py` from the `start::<16>` files: the same instructions at other addresses, with seed length 24 or 32. |
| `Harness/Shake/Thash16*.lean` | `thash::<16>`: `pro` calls `start::<16>` by its contract; `val_loop` (generated) absorbs the 16-byte value; `fin` copies the sponge (`memcpy`), pads and permutes the copy; `out_raw` proves the NEON byte extraction and the 16 byte stores. `thash16_ok`: given `MemsetOk` and `MemcpyOk`, `thash::<16>` writes `Spec.shake256 (PK.seed ++ ADRS.bytes ++ M) 16` to its output. |
| `Harness/Shake/Thash{24,32}*.lean` | Generated by `gen/thash_lean.py`. `thash::<24>`/`<32>` keep the sponge copy and squeeze into a stack buffer, then `memcpy` it out: `pro`, `val_loop`, `fin` (copy, zero the buffer, pad, permute), `sq_raw` (the unrolled squeeze, `4 + 13N` steps), `epi` (`memcpy`, restore, return). `thash{24,32}_ok`: given `MemsetOk` and `MemcpyOk`, the output holds `Spec.shake256 (PK.seed ++ ADRS.bytes ++ M) N`. |
| `Harness/Shake/ThashPair{16,24,32}*.lean` | `thash_pair::<N>`: `thash` with two inlined absorbs (`va_loop`, `vb_loop`) and a 64-byte saved-register area. `<24>`/`<32>` come from `gen/thash_lean.py ... pair`; `<16>` from `gen/pair16_lean.py`, which reuses `thash::<16>`'s NEON output proof (`out_raw`, one more restore) and `fin`. `thashPair{16,24,32}_ok`: the output holds `Spec.shake256 (PK.seed ++ ADRS.bytes ++ M₁ ++ M₂) N`. |
| `Harness/Shake/HMsg{16,24,32}*.lean` | `hash::h_msg::<N>`, from `gen/hmsg_lean.py`. `pro`: prologue and `memset` of the sponge. `mid`: the `R`, `PK.seed` and `PK.root` loops (N bytes each) and the message loop, which absorbs a slice of any length (`ml_loop`, from `gen/absorbv.lean.tmpl`). `alloc`: the harness's inline bump allocator. Its overflow and null-pointer branches are ruled out by the contract's `off + m ≤ 2^24`, and the buffer is zeroed by `memset`. `epi`: the `Vec` written, the sponge copied (`memcpy`) and squeezed by `Sponge::finish` (`call_finish`, through `finish_ok`), registers restored. `hMsgN_ok`: given `MemsetOk` and `MemcpyOk`, the arena buffer at `HEAP + off` holds `finishRef` of `R ‖ PK.seed ‖ PK.root ‖ M` absorbed from zero. The offset cell moves to `off + m`. `hMsgN_eq_spec`: for a SHAKE parameter set that buffer is `Spec.Hmsg`. |
| `Harness/Shake/Xmss16{Code,Loops,Out,Chain,Wots}.lean` | `xmss_node::<16>`'s leaf pieces. `fstep`/`fchain`: one WOTS+ chain step (`thash` inlined into the stack sponge at `sp + 368`, finished by `memcpy`, pad and `permute`) and the 15-step chain loop. `cprf`: the secret value `PRF(PK.seed, SK.seed, ADRS)` through `thash::<16>`. `cpk`: the chain end absorbed into the public-key sponge. `cbody`/`cloop`: the 35 chains by induction. `lset`, `lfin`, `lout`: the sponge set-up, the final squeeze, and the NEON byte stores to `out`. |
| `Harness/Shake/Xmss16Leaf.lean` | `leaf`: from `0x22513c` to the epilogue, the WOTS+ public key `wotsH` (`T_len` of the 35 chain ends) is written to `out`. |
| `Harness/Shake/Xmss16Frame.lean` | `xpro`/`xepi`: prologue (twelve saves, the 784-byte frame, branch on `z`) and epilogue. `treeTyp_eq_elf`: the TREE word at `0x200308` is the ELF's. `xrec`: the recursive case, two self-calls by the contract one level down, then `thash_pair` under ADRS `(layer, tree, TREE, 0, z, i)`. `bfi_eq`: the right child's index `(i <<< 1) ||| 1`. |
| `Harness/Shake/Xmss16Node.lean` | `xmss16Spec z` and `xmss16_ok`: for every height `z < 32`, given `MemsetOk`/`MemcpyOk`, `out` holds `xmssH seed sk layer tree z i` (frame `880·(z+1) + 1008` bytes). Proved by induction on `z` through `node_ok`. |
| `Harness/Shake/Xmss16Spec.lean` | `wotsH_eq_spec`: the leaf is `Spec.wotsPkGen` (Algorithm 6). `xmssH_eq_spec`/`xmss16_eq_spec`: `xmssH … z i = Spec.xmssNode p SK.seed i z PK.seed adrs` (Algorithm 9) for SHAKE parameter sets with `n = 16`, when `(i + 1)·2^z ≤ 2^32`. With `xmss16_ok`, `xmss_node::<16>` computes the spec's `xmss_node`. |
| `Harness/Shake/Xmss24*.lean` | `xmss_node::<24>` (SHAKE-192): the same structure as `<16>`, with 51 chains, an 832-byte frame and `thash::<24>`/`thash_pair::<24>`. `xmss24_ok`: `out` holds `xmssH … z i` for every `z < 32` (frame `832·(z+1) + 1024`). `xmss24_eq_spec`: that is `Spec.xmssNode` for SHAKE parameter sets with `n = 24`. |
| `Harness/Shake/Wots32*.lean` | `wots_pk_gen::<32>` (SHAKE-256 sets, an out-of-line function called by `xmss_node::<32>`). `Wots32Chain`: one chain step (`wstep`), keeping 32-byte buffers as four `↦₆₄` words because the `ldp`/`stp` q rules read 64-bit cells. `Wots32Wots`: the 15-step chain (`wchain`), PRF (`cprf`), public-key absorb (`cpk`) and the 67-chain loop (`cloop`). `Wots32Leaf`: `wots_main`, the whole function: given `MemcpyOk` and the `start`/`thash` contracts, `out` holds `wotsPk` (`T_len` of the 67 chain ends). `Wots32Spec`: `wotsPk_eq_spec`, that is `Spec.wotsPkGen` for SHAKE parameter sets with `n = 32`. |
| `Harness/Shake/Xmss32{Node,Spec}.lean` | `xmss_node::<32>`: a 160-byte frame (children at `sp`/`sp + 32`, address at `sp + 64`, eight saves). `xpro`/`xepi`, `leafc` (the leaf calls `wots_pk_gen::<32>`), `xrec` (two self-calls and `thash_pair::<32>`). `xmss32_ok`: for every `z < 32`, `out` holds `xmssH … z i` (frame `160·(z+1) + 1856`). `xmss32_eq_spec`: that is `Spec.xmssNode` for SHAKE parameter sets with `n = 32`. |
| `Harness/Shake/Fors{16,24,32}{Code,Node}.lean`, `ForsSpec.lean` | `fors_node::<N>` (`0x2288c0`, `0x22a884`, `0x22c954`): a 144-byte (`<16>`) or 160-byte frame holding the node address, the two children (or the secret value and the `FORS_PRF` address) and eight saves. `xpro`/`xepi`, `leafc` (`thash` as PRF, then `F`), `xrec` (two self-calls and `thash_pair`). `forsN_ok`: for every `z < 32`, `out` holds `forsH … z i` (frame `144·(z+1) + 1008` for `<16>`, `160·(z+1) + 1008` otherwise). `forsH_eq_spec`/`forsN_eq_spec`: that is `Spec.forsNode` for SHAKE parameter sets with `n = N`, under any address whose layer, tree, type and key pair are the words the function reads. |
| `Harness/Shake/Fpk16*.lean` | `fors_pk_from_sig::<16>` (`0x2289d0`, a 560-byte frame and twelve saves). `Fpk16B2b`: the inlined `base_2b` loop pushing digits into a `Vec<u32>` (`grow_one` over the bump arena). `Fpk16Mid`: the `FORS_ROOTS` address and `start`. `Fpk16Climb`/`Tree`/`Trees`: per tree, the leaf `F` then `a` climb steps choosing `H(node ‖ auth)` or `H(auth ‖ node)` on the parity of `ti = i·2^a + d`, each root absorbed into the sponge. `Fpk16Fin`: `finish` and the 16 output bytes. `Fpk16Frame`: `fpro`/`fepi`. `Fpk16Body`: entry to `ret`. `Fpk16Ok`: `fpk16Spec`/`fpk16_ok` (frame `1664` bytes, heap from `off0` to some `off ≤ 2^24`). `Fpk16Spec`: `fpk16_eq_spec`, the output is `Spec.forsPkFromSig`; below height `a` the bits of `ti` and the digit agree (`ti_par`). |
| `Harness/Shake/Fpk24*.lean` | `fors_pk_from_sig::<24>` (`0x22a994`, a 576-byte frame and twelve saves), the same structure as `n = 16` with 24-byte nodes: `Fpk24Mid` (`setup`), `Fpk24Climb`/`Tree`/`Trees`, `Fpk24Fin` (`finish`, 24 output bytes), `Fpk24Frame`, `Fpk24Body`. `Fpk24Ok`: `fpk24Spec`/`fpk24_ok` (frame `1696` bytes). `Fpk24Spec`: `fpk24_eq_spec`, the output is `Spec.forsPkFromSig` for `n = 24`. |
| `Harness/Shake/Fpk32*.lean` | `fors_pk_from_sig::<32>` (`0x22ca64`, a 592-byte frame and twelve saves), the same structure with 32-byte nodes: `Fpk32Mid` (`setup`), `Fpk32Climb`/`Tree`/`Trees`, `Fpk32Sq` and `Fpk32Fin` (`finish`, a 32-byte squeeze into `sp + 0x230` after a `q`-pair zeroing), `Fpk32Frame`, `Fpk32Body`. `Fpk32Ok`: `fpk32Spec`/`fpk32_ok` (frame `1712` bytes). `Fpk32Spec`: `fpk32_eq_spec`, the output is `Spec.forsPkFromSig` for `n = 32`. |
| `Harness/Alloc/DoReserve*.lean` | `RawVec::reserve::do_reserve_and_handle` (`0x218c88`): new capacity `max(len + add, 2·cap, 4)`, a fresh arena block, the old contents copied (`doReserveSpec`, `dr_ok` given `MemcpyOk`). |
| `Harness/Shake/WDig16*.lean` | `wots_digits::<16>` (`0x219618`, 240-byte frame). `Pro`: prologue. `Push`/`Loop`: the 32 nibbles pushed into a `Vec<u32>` (`grow_one`; the capacity bound `cap ≤ 2·len + 4` is the invariant `VecB`). `Lanes`/`Csum`: the NEON checksum block (`add v.4s`, `addv`) as `7680 − (Σ << 4)`. `Tail`: the three checksum digits via a second `Vec`, then `reserve(3)` when the digit buffer is short, then `extend` and `ret`. `Glue`/`Ok`: `wdig16Spec`/`wdig16_ok`. `Spec`: `wotsDigits_eq`, the 35 digits are `Spec.wotsDigits` (Algorithm 7, lines 1–7). |
| `Harness/Shake/Xpk16*.lean` | `xmss_pk_from_sig::<16>` (`0x228ee4`, a 944-byte frame and twelve saves; the layer is a stack argument). `Pro`: prologue, the `wots_digits` call, `start` of the `WOTS_PK` sponge (`ppro`, `call_wdig16`, `pset`). `Load`/`Chain`/`Wots`/`Loops`/`Body`/`Outer`: the 35 chains, each loaded from the signature, advanced `15 − d` steps with `F`, copied out and absorbed (`oloop`, invariant `InvP`). `Tail`/`Frame`: `finish` into the WOTS+ key (`pmid`). `Climb`: `h'` climb steps on the parity of `idx` (`xloop`). `Core`: loop to root (`pcore`). `Frame`: copy to `out`, epilogue (`xexit`). `Ok`: `xpk16Spec`/`xpk16_ok` (frame `1952` bytes; the digit vector stays on the arena). `Spec`: `xpk16_eq_spec`, the output is `Spec.xmssPkFromSig` (Algorithm 11). |
| `Harness/Shake/Xpk24*.lean` | `xmss_pk_from_sig::<24>` (`0x22ae88`, a 928-byte frame). The same structure as `Xpk16` with 51 chains and 24-byte nodes: `Pro` (`ppro`, `pset`), `Load`/`Chain`/`Wots`/`Loops`/`Body`/`Outer` (the chains, `oloop`), `Tail` (`pfin`, `pnode`), `Climb` (`xloop`), `Core` (`pcore`), `Frame` (`xinit`, `xexit`), `Ok`: `call_wdig24`, `xpk24Spec`/`xpk24_ok` (1952-byte stack). `Spec`/`Ok`: `xpk24_eq_spec`, `xpk24_wdig_spec`, the output is `Spec.xmssPkFromSig` for `n = 24`. |
| `Harness/Shake/Xpk32*.lean` | `xmss_pk_from_sig::<32>` (`0x22cfa4`, a 960-byte frame). As `Xpk24` with 67 chains and 32-byte nodes; `Ok`: `call_wdig32`, `xpk32Spec`/`xpk32_ok` (1984-byte stack; `pset`'s ADRS is weakened to its 28 bytes and merged back into the frame by `m624b`). `Spec`/`Ok`: `xpk32_eq_spec`, `xpk32_wdig_spec`, the output is `Spec.xmssPkFromSig` for `n = 32`. |
| `Harness/Shake/WDig24*.lean` | `wots_digits::<24>` (`0x21e330`, 304-byte frame; 416 bytes with callees). `Loop`: prologue, digit push and the 24-byte loop. `Csum`: the checksum block as `11520 − (Σ << 4)`. `Tail`: the three checksum digits and `reserve`. `Glue`/`Ok`: `wdig24Spec`/`wdig24_ok` (the arena grows by at most 2000 bytes). `Spec`: `wotsDigits_eq`, the 51 digits are `Spec.wotsDigits` for `n = 24`. |
| `Harness/Shake/WDig32*.lean` | `wots_digits::<32>` (`0x222b40`, 368-byte frame; 480 with callees). As `WDig24` with 64 message digits; the binary computes the checksum as `960 − Σ` and extracts its digits with `ubfx`, which `sh4` (`Glue`) equates with `Spec.wotsDigits`'s. `wdig32_ok` (the arena grows by at most 2600 bytes), `wotsDigits_eq` for `n = 32`. |
| `Harness/Shake/Vfy{16,24,32}Code.lean`, `Ht{16,24,32}*.lean` | The hypertree loop inside `slh_verify_internal::<N>` (FIPS 205 Algorithm 13). `Head` (`vhead`): the bound check on the next XMSS signature and the arguments of `xmss_pk_from_sig`. `Tail` (`vtail`): the root copied back as the next node, `j + 1`, the next leaf `tree mod 2^h'` and tree `tree >> h'`, the loop branch. `Ht16Loop`: `call_xpk16`, one layer (`vstep`) and the loop (`vloop`, the arena grows by at most 1200 bytes per layer). `Ht16Spec`: `ht16_eq_spec`, the fold `htStep` from layer 0 is `Spec.htVerify`'s. `Ht24Loop`/`Ht24Spec`: the same for `n = 24` (`call_xpk24`, 2000 bytes of arena per layer, `ht24_eq_spec`). `Ht32Loop`/`Ht32Spec`: `n = 32` (`call_xpk32`, 2600 bytes per layer, `ht32_eq_spec`). |
| `Harness/Shake/Kg{16,24,32}{Code,Frame,Ok}.lean` | `slh_keygen_internal::<N>` for SHAKE `n = 16/24/32` (`0x224f80`, `0x225fbc`, `0x226afc`; FIPS 205 Algorithm 18). `Frame`: PK.seed copied onto the stack by halfwords (`seed_eq`, `gather_hw`), prologue/epilogue (`kpro`, `kepi`), the six `memcpy` blocks (`cp1`…`cp6`). `Ok`: `kg{n}_ok` (given `MemsetOk` and `MemcpyOk`): SK = `skSeed ‖ skPrf ‖ pkSeed ‖ root`, PK = `pkSeed ‖ root` with `root = xmssH pkSeed skSeed (d-1) 0 h' 0`; `kg{n}_eq_spec`: that pair is `Spec.slhKeygenInternal`'s. |
| `Harness/Shake/Vfy16{Nat,Pro,Dig,Cmp,Blk,Init,Call,Spec,Fin,Mid,Tail,Main,Ok}.lean` | `slh_verify_internal::<16>` (`0x22d780`, FIPS 205 Algorithm 20), for any valid SHAKE parameter set with `n = 16`. Length check, `h_msg` call, digest split into FORS indices, tree and leaf, `fors_pk_from_sig`, the hypertree loop (`Ht16`), and the root compare. `vfy16_ok`: given the `h_msg`, `fors_pk_from_sig` and `xmss_pk_from_sig` contracts, `x0 = 1` exactly when `Spec.slhVerifyInternal p msg sig pk`, and the heap only grows. A signature of the wrong length returns 0. `shake_128s_valid`, `shake_128f_valid`. |
| `Harness/Shake/Vfy{24,32}*.lean`, `VfySpec.lean`, `VfyGen.lean`, `VfyMemcmp.lean` | `slh_verify_internal::<24>` (`0x22dbd4`) and `<32>` (`0x22e080`). `vfy24_ok`/`vfy32_ok`: given the `h_msg`, `fors_pk_from_sig` and `xmss_pk_from_sig` contracts and `MemcmpOk` (these binaries compare the root with `memcmp`), `x0 = 1` exactly when `Spec.slhVerifyInternal` accepts. `VfySpec.vfy_eq_spec`: FIPS 205 Algorithm 20 from the three callee equations, with no addresses and for any `n`. |
