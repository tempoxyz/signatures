# x86-64 AVX-512 binary proof: `slhdsa::shake256::stream_x86::absorb`

> **Pinned `rust-pq` baseline**: This suite verifies checked-in machine code (`KeccakAvx/Code.lean`) compiled from the external `rust-pq` (`slhdsa`) crate, NOT the in-repo RustCrypto `slh-dsa` crate. For the live RustCrypto `slh-dsa` ELF proof with reproducible double-build, see [`../slhdsa-rustcrypto/`](../slhdsa-rustcrypto/README.md).

**Status: complete (pinned `rust-pq` reference ELF).** `KeccakAvx.absorb_correct` proves that the exact machine code of the
function, run from its entry on the Janus x86-64 semantics (`Program.run`), returns to its caller
with the 200-byte state buffer holding the specification's absorb of the input: Keccak-f[1600]
(`Spec.Keccak.permute`, copied verbatim from `lean/Spec/Shake256.lean`) applied after XORing each
136-byte block. `KeccakAvx.absorb_nonvacuous` instantiates every hypothesis on a concrete state.
Axioms: `propext`, `Classical.choice`, `Quot.sound` only; no `sorry`, `native_decide` or `bv_decide`.

## Headline theorem (`KeccakAvx/Main.lean`)

```lean
theorem absorb_correct (s0 : State) (P I n F : Nat) (hS : Setup P I n F s0.mem)
    (hrip : s0.rip = BitVec.ofNat 64 base) (hrdi : s0.regs 7 = BitVec.ofNat 64 P)
    (hrsi : s0.regs 6 = BitVec.ofNat 64 I) (hrdx : s0.regs 2 = BitVec.ofNat 64 n) (hn : n < 2 ^ 64)
    (hrsp : s0.regs 4 = BitVec.ofNat 64 F)
    (hret : OutCode (s0.mem.readLE F 8)) (hret47 : s0.mem.readLE F 8 < 2 ^ 47) :
    ∃ k s', (program.withExit (s0.mem.readLE F 8)).run k s0 = .ok (.returned s') ∧
      lanesAt s'.mem P = absorbN s0.mem I (lanesAt s0.mem P) (n / 136) ∧
      s'.rip = BitVec.ofNat 64 (s0.mem.readLE F 8) ∧
      s'.regs 4 = BitVec.ofNat 64 (F + 8) ∧
      (∀ a, (a < P ∨ P + 200 ≤ a) → s'.mem.bytes a = s0.mem.bytes a) ∧
      s'.mem.regions = s0.mem.regions
```

- System V arguments: `rdi` = state buffer P (25 little-endian lanes), `rsi` = input I,
  `rdx` = byte length n; `rsp` = F holds the return address, which lies outside the function.
- `Setup`: P writable for 200 bytes, each of the `n / 136` input blocks and the return slot
  readable, the buffer disjoint from the input and the return slot, addresses below 2^47
  (with the slack the 64-byte vector loads read past the last block), and `.rodata` loaded
  (`program.DataLoaded`).
- Conclusion: the run returns (`ret` to the caller, `rsp` popped), the buffer equals
  `absorbN` over the `n / 136` full blocks (trailing bytes are not consumed, as in the Rust
  source), and no byte outside the buffer and no region changes.

## Proof structure

- `fixture/`, `build.sh`: rustc 1.99.0 (`compiler.txt`), static non-PIE, reproducible. Load-image sha256 (allocated sections)
  `9dc57c5d3b730611fe14c2763c7b2ddf63b01d03d78c528daa974afa617b6cd1`; symbol at `0x2023c0`, 1172 bytes,
  180 instructions (EVEX/AVX-512 vmovdqu64, vpternlogq, vprolq/vprolvq, vpermq/vpermt2q,
  vshufi64x2, vinserti64x2/x4, masked loads, kmovw; AVX vpxor/vpblendd; scalar control flow).
  `.rodata` at `0x2001c0`, 1792 bytes. Hashes in `fixture.json`.
- `Code.lean`: code and `.rodata` bytes generated from the ELF by `gen/emit_lean.py`.
- `Spec.lean`: verbatim Keccak block of the repository specification.
- `Expr.lean`: 64-bit lane expressions, a sound XOR normaliser (`E.norm_eval`) and the
  symbolic round (`eval_roundE`).
- `Machine.lean`: the abstract interpreter (`Op`, `aexec`, `runA`) over GPRs, ZMM lanes and
  k-masks, decoding the real bytes through Janus `decode`.
- `Lanes.lean`, `Regs.lean`: lane-level facts about Janus vector semantics.
- `Sound2.lean`: `aexec_sound` (each abstract step matches one Janus `exec` step) and
  `runA_sound` (a successful abstract run yields real `Program.Steps`), plus `fetch_at`.
- `Segments.lean`, `Checks.lean`: abstract runs over each straight-line segment (prologue,
  setup, rate XOR, two-round loop body, epilogue) and their Boolean checks, each closed by
  `decide +kernel` on the real bytes (`checkB_ok`: the body computes two Keccak rounds with the
  round constants read from `.rodata`).
- `Scalar.lean`, `Loop.lean`: the scalar block count, loop control and `ret` stepped against Janus.
- `Main.lean`: loop invariants at offsets 352 and 432, induction over 12 two-round iterations
  and over blocks, the round-constant table check, and `absorb_correct`.
- `Example.lean`: `absorb_nonvacuous`, one read-only input block, P = 0x60000000.

## Checking

`python3 -I -B check.py` verifies the checked-in `Code.lean` hashes against `fixture.json`,
verifies the pinned Janus revision, checks the verbatim spec copy, runs `lake build`, audits
the axioms of the headline theorems, scans for forbidden constructs, and runs an unmutated temp
baseline + four negative controls (each required to fail specifically in `KeccakAvx`). Pass
`--rebuild-elf` only when an external `rust-pq` checkout is mounted at `../../rust`.
