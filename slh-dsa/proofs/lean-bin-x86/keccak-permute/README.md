# x86-64 binary proof: `slhdsa::shake256::permute` (Keccak-f[1600])

A Lean proof, over the Janus x86-64 semantics, that the 1382 bytes (348 instructions) of
`slhdsa::shake256::permute` in a reproducibly built static x86-64 ELF compute
`Spec.Keccak.permute` (FIPS 202 Keccak-f[1600]) on the 25-lane state they are given.

- Fixture: `fixture/` (links the repository's `rust/` crate), built by `build.sh` with
  rustc 1.99.0, `-C target-cpu=x86-64 -C target-feature=-avx,-avx2`, static non-PIE.
  Load-image sha256 (allocated sections) `088df174a2c8ff479c76a9f4cf4da0213aad4f84163028cf5de59f877c5f2f48`, symbol at
  `0x201680`; hashes in `fixture.json`.
- `KeccakX86/Code.lean` is generated from the ELF by `gen/emit_lean.py` (code and `.rodata`).
- `KeccakX86/Spec.lean` is a verbatim copy of the Keccak part of `lean/Spec/Shake256.lean`.
- `KeccakX86/Expr.lean`, `Machine.lean`, `Segments.lean`: a symbolic executor over a
  64-bit expression language; `checkAll_ok` (`decide +kernel`) checks every straight-line
  segment of the code against the specification's round.
- `KeccakX86/Sound.lean`: `runA_sound`, soundness of that executor against Janus `Program.run`.
- `KeccakX86/Main.lean`: `body`, `loop` (24 rounds), and the headline `permute_correct`:
  from any state with `rip = base`, a 248-byte frame and a disjoint 200-byte buffer at `rdi`,
  the program returns to the caller's return address with the buffer equal to
  `Spec.Keccak.permute` of its old contents, `rsp + 8`, rbx/rbp/r12–r15 preserved, and no
  memory outside the frame and buffer changed.
- `KeccakX86/Example.lean`: `permute_nonvacuous`, a concrete state meeting every hypothesis.

Axioms: `propext`, `Quot.sound`, `Classical.choice` (the last from core `simp` lemmas);
no `sorry`, `native_decide` or `bv_decide`.

Run `python3 -I check.py` to rebuild twice, compare hashes, regenerate `Code.lean`, check the
spec copy, run the bytes natively against a Python FIPS 202 reference (1006 states plus 100
chained), build the Lean project, audit axioms and run four negative controls (mutated code,
`.rodata` and spec bytes must break the build).
