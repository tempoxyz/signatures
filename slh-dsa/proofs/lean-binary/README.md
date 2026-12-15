# lean-binary: the AArch64 machine code of `sha256::compress_portable`

A Lean proof that the release AArch64 machine code of
`slhdsa::sha256::compress_portable` (and the library's `sha256::schedule` it
calls) computes `Spec.SHA256.compress` from `lean/Spec/Sha256.lean`.

Check it with `scripts/check-binary-compress.sh`: it rebuilds `harness/` for
`aarch64-unknown-linux-gnu`, regenerates `RpqBinary/Program.lean` from the ELF with
`scripts/binary-compress/gen.py` and fails if it differs, rejects `sorry`,
`axiom`, `native_decide` and `bv_decide`, builds the library and checks that the
headline depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Files

| File | What it is |
| --- | --- |
| `harness/` | `rpq_compress_portable`, an `#[inline(never)]` wrapper giving the inlined function a symbol |
| `RpqBinary/Model.lean` | Fail-closed decoder and semantics for exactly the A64 encodings used (anything else stops) |
| `RpqBinary/Program.lean` | Generated: the 247 instruction words at their link addresses (never edit) |
| `RpqBinary/Exec.lean`, `Lemmas.lean` | `Runs`, step tactics, memory lemmas |
| `RpqBinary/Round.lean`, `Schedule.lean`, `Sched*.lean` | The 64-round loop and the `schedule` call |
| `RpqBinary/CompressParts.lean`, `Compress.lean` | Prologue, loads, epilogue and the headline |
| `sail/` | The hand model compared with the official Sail Arm model (`scripts/check-binary-sail.sh`, `sail/README.md`) |

## What is proved

`RpqBinary.compress_portable_correct`: from the entry at 0x8c70 with a 16-byte aligned
`sp`, x0 pointing at the eight state words, the 64-byte block at `x1 + x3` with
`x3 + 64 ≤ x2`, the K table bytes at their link address, and the 0x270 bytes of
stack below `sp` disjoint from the state, block, K table and the 32-byte result
buffer at x8, the code runs 3176 instructions without faulting or reaching an
undecoded word and returns to x30 with `sp` and x19-x30 restored, the result
buffer holding `Spec.SHA256.compress st blk`, and memory outside that stack and the
result buffer unchanged.

## What is assumed

* The semantics in `Model.lean` are those of the processor for these encodings
  (EL0, little-endian, flat memory, no alignment faults for data, SP alignment
  checking on). `sail/` ties the decoder and each instruction to the official
  Sail Arm model; see `sail/README.md` for which instruction classes are proved
  equal and which are only differentially tested.
* The loader maps the text and the K table at their link-time addresses
  (load bias 0, as in the ELF) and instruction fetch reads that text.
* The caller follows AAPCS64 for `fn(&[u32; 8], &[u8], usize) -> [u32; 8]` and the
  separation hypotheses above hold. Bounds checks and panics in the Rust source
  are outside the proved path (`x3 + 64 ≤ x2` is a hypothesis).
* Only this build is covered: a toolchain or source change that moves the code
  makes `gen.py` or the proof fail.
