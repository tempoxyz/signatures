# x86-64 binary proofs: freestanding SLH-DSA harness

For **each of the six SHAKE parameter sets**, the pinned x86-64 program starting
at the ELF entry returns exactly the FIPS 205 secret key followed by the public key,
and exits successfully, for **every** correctly sized triple of seeds. This is a
machine-code proof, not a check on a list of vectors.

The six statements in [Keygen.lean](HarnessX86/Keygen.lean) instantiate
`KeygenCorrect` with selectors 6–11. They conclude `Process.ElfCorrect`:
for every valid initial register/stack state and input, there is a finite execution
in the Janus + Linux model with that output and status. The observation includes
both writes. No contract about the cryptographic callees is left as a hypothesis.

| Whole process: successful requests | Keygen | Sign | Verify |
| --- | --- | --- | --- |
| SHAKE-128s/f, 192s/f, 256s/f | 6/6 | 0/6 | 0/6 |
| SHA2-128s/f, 192s/f, 256s/f | 0/6 | 0/6 | 0/6 |

Other successful operations are not claimed proved. Empty and one-byte inputs,
full input buffers, and unknown selectors have separate rejection proofs. Primitive
proofs and native tests do not increase the table counts.

## Fixture

> **Pinned `rust-pq` baseline**: This suite verifies checked-in machine code (`HarnessX86/Code.lean` and `HarnessX86/Image.lean`) compiled from the external `rust-pq` (`slhdsa`) crate, NOT the in-repo RustCrypto `slh-dsa` crate. For the live RustCrypto `slh-dsa` ELF proof with reproducible double-build, see [`../slhdsa-rustcrypto/`](../slhdsa-rustcrypto/README.md).

- `fixture/` is the historical `rust-pq` harness fixture (external `rust/` crate is not vendored in this repository), originally built by `build.sh` with
  rustc 1.99.0 (pinned in `compiler.txt`), `-C target-cpu=x86-64 -C target-feature=-avx,-avx2`,
  static non-PIE, fat LTO, no build id, remapped paths.
- Load-image sha256 (allocated sections) `28c8f617ebac568aa9efa4ab201d49077952801d2eeff28323c04befad97032a`; per-function hashes and
  addresses in `fixture.json`:

| function | address | bytes | instructions |
|---|---|---|---|
| `slhdsa::shake256::permute` | 0x21a3c0 | 1382 | 348 |
| `slhdsa::shake256::Sponge::finish` | 0x21a930 | 162 | 50 |
| `bcmp` | 0x205960 | 45 | 16 |
| `memcmp` (tail jump to `bcmp`) | 0x226d98 | 5 | 1 |

The `memcpy` proof covers the 208-byte copies used by the SHAKE path, not arbitrary
lengths. The presence of a routine such as `memset` in the image does not by itself
establish a contract for it.

## Lean development (`HarnessX86/`)

- `Code.lean`: generated from the ELF by `gen/emit_lean.py` (code of every function above and
  `.rodata`'s round-constant table).
- `Spec.lean`: imports `Spec.Keys` from the existing `lean/Spec/` library through
  Lake's `srcDir`. In particular, the statement uses the repository definition of
  `Spec.slhKeygenInternal` (Algorithm 18) and its actual hash functions.
- `Image.lean`, `Process.lean`, `Start.lean`, `Dispatch.lean`, `Tables.lean` and `Input.lean`:
  the entry point, four validated PT_LOADs, complete linked text, Linux transitions,
  read/EOF loop, indirect jump table, loader-derived memory, initial stack and constants.
- `SeedProof.lean`, `HashProof.lean`, `RateProof.lean`, `Wots.lean` and `Xmss.lean`:
  SHAKE address encoding and absorption, WOTS+ chains, including rate crossings,
  plus induction on the subtree height for both recursive calls of Algorithm 9.
- `KRoot.lean`, `KPack.lean`, `Keygen.lean`, `Write.lean` and `Stdout.lean`:
  the set-specific wrappers, construction of both keys, linked write loop and exit.
- `Expr.lean`, `Machine.lean`, `Segments.lean`, `Sound.lean`: a symbolic executor over a 64-bit
  expression language, kernel-checked segment by segment (`decide +kernel`), and its soundness
  against Janus `Program.run`.
- `Main.lean`: **`permute_correct`** — from `rip = permute`, a 248-byte frame and a disjoint
  200-byte buffer at RDI, the program returns to its return address with the buffer equal to
  `Spec.Keccak.permute` of its old contents, RSP + 8, callee-saved registers preserved and no
  memory outside the frame and buffer changed. `Example.lean`: **`permute_nonvacuous`**.
- `Memcmp.lean`: **`bcmp_correct`**, **`memcmp_correct`** — the 32-bit result has the sign of the
  lexicographic comparison of the n bytes at RDI and RSI, memory untouched.
  `MemcmpExample.lean`: **`memcmp_nonvacuous`** ("abc" < "abd").
- `Finish.lean`: **`permute_summary`**, `permute_correct` restated as a Janus `Summary` callee contract
  (`PermPre`/`PermPost`), and `FinPre`, the precondition of `finish`.
- `FinishProof.lean`: **`sponge_finish_correct`** — from `rip = finish`, the sponge (25 lanes plus
  absorb position < 200) at RDI, an n-byte output buffer at RSI/RDX and a 296-byte stack window,
  all disjoint, the code returns with the n output bytes equal to
  `Spec.Keccak.squeeze (Spec.Keccak.finalize (lanes, pos)) 0 n`, RSP + 8, callee-saved registers
  preserved and only the frame, sponge and buffer changed. Both `call permute` sites (after
  padding, and at every 136-byte block boundary in the squeeze loop) are discharged with
  `ReachesRet.call permute_summary`; the permutation is not re-executed.
  **`sponge_finish_shake256`**: if the sponge holds `msg.foldl feed initial`, the output is
  `Spec.shake256 msg n`.
- `FinishExample.lean`: **`sponge_finish_nonvacuous`** (a concrete state meeting every hypothesis,
  writing SHAKE256("", 32)), **`shake256_empty_kat`** (the spec equals the FIPS 202 known answer
  `46b9dd2b…6ed5762f`) and **`sponge_finish_kat`** (so the compiled code writes it).

Axioms of every headline theorem: `propext`, `Quot.sound`, `Classical.choice` (the last from core
`simp` lemmas). No `sorry`, `admit`, `native_decide`, `bv_decide`, `axiom`, `implemented_by` or
`extern`.

## Checking

    python3 -I -B check.py [--rebuild-elf] [--skip-negative]

Fail-closed; exit 0 only if every step passes. By default in this repository, verifies the
checked-in `Code.lean` byte hashes against `fixture.json`, checks the pinned Janus revision,
verifies the shared `Spec` import and `vectors/` ACVP presence, runs `lake build`, audits all
39 headline theorems' axioms, scans for forbidden constructs, and runs an unmutated temp baseline
plus five negative controls (each required to fail specifically in `HarnessX86`). Passing
`--rebuild-elf` (when an external `rust-pq` checkout is mounted at `../../rust`) additionally
builds the ELF twice in separate target
directories and requires identical bytes matching `fixture.json`; regenerates `Code.lean`
and `Image.lean` and requires them unchanged; checks the shared spec import; runs the ELF
live (`gen/live_test.py`: ACVP keyGen/sigGen/sigVer for SLH-DSA-SHAKE-128s/f and SHA2-128s/f, plus a
keygen → sign → verify round trip with tampered signature/message/context rejected); builds the
Lean project (every `HarnessX86/*.lean` imported) and audits the headline theorems' axioms; scans
for forbidden constructs; and runs negative controls (flipped `permute`, `bcmp` and `finish` code
bytes, a flipped `.rodata` byte and a changed spec rotation must each break the build).

## Trust base

The Lean 4 v4.34.1 kernel, pinned Janus instruction and memory semantics, and
the repository specifications are trusted. The Python extraction (`gen/elfinfo.py`,
`gen/emit_lean.py`, `gen/emit_image.py`) binds the formal program to the linked bytes.
The loader checks the ELF header and program headers and supplies the memory mapping,
including zero-fill, read-only GOT after RELRO, and a writable 256 KiB stack window.
The section-directory offset is a parameter, not part of instruction dispatch.
The initial stack pointer is 16-byte aligned, above the image and below 2^47;
`boot_valid` provides a witness.

`Runs` models a static, single-threaded process with the ABI direction flag clear.
Ordinary intervals are Janus `Program.Steps`; only decoded syscalls may transfer to
the Linux rules. They assume a finite blocking input stream, full available reads,
successful full writes and exit, allowing arbitrary RCX/R11/flags clobbers on return.
This is not a proof about short writes, asynchronous interference, the Linux kernel,
compiler correctness, constant time, unforgeability, or other builds.
