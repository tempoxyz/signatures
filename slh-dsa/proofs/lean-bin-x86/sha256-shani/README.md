# x86-64 binary proof: `rust_pq_sha256_compress` (SHA-NI SHA-256 compression)

A Lean proof, over the Janus x86-64 semantics, that the 835 bytes (184 instructions) of
`rust_pq_sha256_compress` in a reproducibly built static x86-64 ELF compute
`Spec.SHA256.compress` (FIPS 180-4 SHA-256 compression function) on the state and block they
are given.

- Fixture: `fixture/` (links the repository's `rust/` crate with the `simd` feature), built by
  `build.sh` with rustc 1.99.0, `-C target-cpu=x86-64 -C target-feature=+sha,+ssse3,+sse4.1,-avx,-avx2`,
  static non-PIE. Load-image sha256 (allocated sections) `136d6676e105d8d24180b339e7f8bab507fcac67631697f6651fb2b114640315`,
  symbol at `0x2012c0`, `.rodata` (round constants and the byte-swap mask, 272 bytes) at
  `0x200160`; hashes in `fixture.json`.
- `Sha256X86/Code.lean` is generated from the ELF by `gen/emit_lean.py` (code and `.rodata`).
- `Sha256X86/Spec.lean` is a verbatim copy of the SHA-256 compression part of
  `lean/Spec/Sha256.lean`.
- `Sha256X86/Lanes.lean`, `Values.lean`, `Rules.lean`: dword-lane facts about the Janus vector
  semantics, the specification unrolled (message schedule, the a/e round sequences), and lane
  rules for `SHA256RNDS2`, `SHA256MSG1/2`, `PSHUFB`, `PALIGNR`, `PBLENDW`, `PSHUFD`, `PADDD`.
- `Sha256X86/Machine.lean`: an abstract interpreter over symbolic 32-bit lanes that decodes the
  real bytes with Janus' decoder; `res_check` (`decide +kernel`) runs it over all 184
  instructions.
- `Sha256X86/Sound.lean`: `runA_sound`, soundness of that interpreter against Janus
  `Program.Steps`.
- `Sha256X86/Main.lean`: the headline `compress_correct`: from any state with `rip = base`,
  `.rodata` loaded, `rdi = D` a writable 32-byte buffer, `rsi = B` a readable 64-byte block not
  overlapping it, and a readable return address at `rsp` outside the buffer pointing outside the
  code (below 2^47), the program returns to that address without faulting, with the buffer's
  eight little-endian words equal to `Spec.SHA256.compress` of their old values and the block,
  `rsp + 8`, every other general-purpose register unchanged, no byte outside the buffer
  changed, and the region map unchanged.
- `Sha256X86/Example.lean`: `compress_nonvacuous`, a concrete state meeting every hypothesis.

Axioms: `propext`, `Quot.sound`, `Classical.choice` (the last from core `simp` lemmas);
no `sorry`, `native_decide` or `bv_decide`.

Run `python3 -I check.py` to rebuild twice, compare hashes, regenerate `Code.lean`, check the
spec copy, run the bytes natively against a Python FIPS 180-4 reference (cross-checked with
hashlib), build the Lean project, audit axioms and run four negative controls (two mutated code
bytes, a mutated `.rodata` round-constant byte and a mutated spec round constant must break the
build).
