# AArch64 instruction models vs. the official Arm Sail model (`tools/arch-cosim/sail`)

Proves the hand-written AArch64 instruction models in
`Aeneas.Std.CoreArch.Raw.AArch64` equal to the official Arm architecture semantics: the
Sail Armv9.4-A model (`rems-project/sail-arm` @ `329d5009`), translated to Lean 4 by the Sail Lean
backend (`sail` @ `e9e7eb31`, Sail 0.20.3) and run against `lean-sail` v10. The proofs are
kernel-checked Lean, with no `sorry` and no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

Each theorem states that, for all register numbers, the Sail `execute` function of the instruction
equals: check Advanced SIMD is enabled, read the source registers with `V_read`, apply the Aeneas
model, write the result with `V_set` (for `INS`, `UMOV` and `DUP` the general register is read
with `X_read` or written with `X_set`; `FMOV Dd, Xn` also keeps Sail's `CheckFPEnabled64`,
`FPCR_read` and `IsMerging` steps on both sides). Theorems with a lane index or shift amount
hold for every value in the range the intrinsic accepts (the side condition is in the table).

## Status

| Intrinsic | Instruction | Theorem (`ArmSailProofs.`) | Status |
| --- | --- | --- | --- |
| `vsha512hq_u64` | `SHA512H` | `sha512h_eq` | proved |
| `vsha512h2q_u64` | `SHA512H2` | `sha512h2_eq` | proved |
| `vsha512su0q_u64` | `SHA512SU0` | `sha512su0_eq` | proved |
| `vsha512su1q_u64` | `SHA512SU1` | `sha512su1_eq` | proved |
| `vsha256hq_u32` | `SHA256H` | `sha256h_eq` | proved |
| `vsha256h2q_u32` | `SHA256H2` | `sha256h2_eq` | proved |
| `vsha256su0q_u32` | `SHA256SU0` | `sched0_eq` | proved |
| `vsha256su1q_u32` | `SHA256SU1` | `sched1_eq` | proved |
| `veor3q_u64` | `EOR3` | `eor3_eq` | proved |
| `vbcaxq_u64` | `BCAX` | `bcax_eq` | proved |
| `vrax1q_u64` | `RAX1` | `rax1_eq` | proved |
| `vxarq_u64` | `XAR` | `xar_eq` | proved |
| `vandq_u32` | `AND` (vector) | `and_eq` | proved |
| `vorrq_u32` | `ORR` (vector) | `orr_eq` | proved |
| `vbicq_u64` | `BIC` (vector) | `bic_eq` | proved |
| `veorq_u64` | `EOR` (vector) | `eor_eq` | proved |
| `vaddq_u32` | `ADD` (vector, 4S) | `add4s_eq` | proved |
| `vaddq_u64` | `ADD` (vector, 2D) | `add2d_eq` | proved |
| `vextq_u16` | `EXT` (`#2k`, `k < 8`) | `ext_8h_eq` | proved |
| `vextq_u32` | `EXT` (`#4k`, `k < 4`) | `ext_4s_eq` | proved |
| `vextq_u64` | `EXT` (`#8k`, `k < 2`) | `ext_2d_eq` | proved |
| `vrev32q_u8` | `REV32` (16B) | `rev32_16b_eq` | proved |
| `vrev32q_u16` | `REV32` (8H) | `rev32_8h_eq` | proved |
| `vrev64q_u8` | `REV64` (16B) | `rev64_16b_eq` | proved |
| `vshlq_n_u32` | `SHL` (4S) | `shl4s_eq` | proved |
| `vshlq_n_u64` | `SHL` (2D) | `shl2d_eq` | proved |
| `vshrq_n_u32` | `USHR` (4S, `0 < n`) | `ushr4s_eq` | proved |
| `vsriq_n_u64` | `SRI` (2D, `n ≤ 64`) | `sri2d_eq` | proved |
| `vdup_n_u8` | `DUP` (general, 8B) | `dup8b_eq` | proved |
| `vdupq_n_u32` | `DUP` (general, 4S) | `dup4s_eq` | proved |
| `vdupq_n_u64` | `DUP` (general, 2D) | `dup2d_eq` | proved |
| `vdup_n_u64` | `FMOV Dd, Xn` | `vdup_n_u64_eq` | proved |
| `vcreate_u64` | `FMOV Dd, Xn` | `vcreate_u64_eq` | proved |
| `vsetq_lane_u16` | `INS` (general, H) | `ins_h_eq` | proved |
| `vsetq_lane_u32` | `INS` (general, S) | `ins_s_eq` | proved |
| `vgetq_lane_u64` | `UMOV Xd, Vn.D[k]` | `umov_d_eq` | proved |
| `vcombine_u8` | `INS Vd.D[1], Vn.D[0]` | `vcombine_u8_eq` | proved |
| `vcombine_u64` | `INS Vd.D[1], Vn.D[0]` | `vcombine_u64_eq` | proved |
| `vget_low_u8` | 64-bit read `V_read n 64` | `vget_low_u8_eq` | proved |
| `vreinterpretq_u16_u32` | none (identity on `V_read n 128`) | `reinterpretq_u16_u32_eq` | proved |
| `vreinterpretq_u16_u64` | none (identity on `V_read n 128`) | `reinterpretq_u16_u64_eq` | proved |
| `vreinterpretq_u32_u16` | none (identity on `V_read n 128`) | `reinterpretq_u32_u16_eq` | proved |
| `vreinterpretq_u32_u8` | none (identity on `V_read n 128`) | `reinterpretq_u32_u8_eq` | proved |
| `vreinterpretq_u64_u8` | none (identity on `V_read n 128`) | `reinterpretq_u64_u8_eq` | proved |
| `vreinterpretq_u8_u32` | none (identity on `V_read n 128`) | `reinterpretq_u8_u32_eq` | proved |
| `vreinterpretq_u8_u64` | none (identity on `V_read n 128`) | `reinterpretq_u8_u64_eq` | proved |

All 46 `Raw.AArch64` intrinsics are proved against Sail. The differential cosimulation in
`../README.md` (QEMU `-cpu max`) also still covers all of them, including encoding and the
compiler's instruction selection, which the proofs do not.

x86-64 is testing only. There is no official Sail (or other machine-readable vendor) x86 model
with SHA-NI or AVX-512: ACL2 `x86isa` covers none of the 7 SHA instructions and none of the
AVX-512 instructions, and `lean-x86` covers `x86-64-v1` (SSE2) only. The 79 x86 intrinsics are
checked by `../cosim.py` on real hardware (Xeon Platinum 8488C, `-O0` and `-O3`: seeds 12345, 1, 2
and 3 at `--per-op 20000`, about 1.18M vectors, 0 mismatches), plus exhaustive SHA-NI
corner-value products.

## Trust base and limits

- The Sail model is sliced to the instructions above with Sail's `:slice` (`gen/slice.isail`) and
  `gen/fixslice.py` makes small mechanical edits so the slice type-checks in Lean
  (`gen/ArmExtras.lean` supplies the few primitives the slice leaves undefined). These steps and
  the Sail Lean backend are trusted.
- `lean-sail` v10 is built with Lean v4.36.0 (the toolchain of the Aeneas library) instead of its
  pinned v4.34.1.
- `V_read`, `V_set`, `X_read`, `X_set`, `CheckFPAdvSIMDEnabled`, `CheckFPAdvSIMDEnabled64`, `CheckFPEnabled64`,
  `FPCR_read` and `IsMerging` are kept as the Sail definitions on both sides
  of each theorem; exception-level, trap and FP-enable behaviour is not modelled beyond them.
- Some intrinsics are register views rather than instructions, and their theorems say so:
  `vget_low_u8_eq` states that Sail's 64-bit read of a V register (`V_read n 64`, used for any
  `Dn` operand) is `vget_low_u8` of its 128-bit read; the `reinterpretq_*_eq` theorems state that
  `vreinterpretq_*` leaves the value read by `V_read n 128` unchanged; `vcombine_u8/u64` are proved
  for `INS Vd.D[1], Vn.D[0]` with both halves taken from the low 64 bits of `Vd` and `Vn`. Which
  instruction the compiler picks (for example `FMOV` or `DUP` for `vdup_n_u64`/`vcreate_u64`,
  `FMOV Xd, Dn` for lane 0 of `vgetq_lane_u64`, or a different move for `vcombine`) is covered
  only by the cosimulation.
- `vcreate_u64_eq` and `vdup_n_u64_eq` assume `d < 32` (the destination is a real V register).
- `gen/gen.sh` rewrites the temporary path Sail writes into one pattern-match-failure message so
  the output is reproducible; that string is the only change to the backend's output.
- Decoding is not covered: each theorem fixes the decoded operands (`datasize`, `esize`,
  `part1`, `invert`, `op`) to the form rust-pq emits. Instruction encoding and the compiler's
  instruction selection are covered only by the cosimulation.

## Running

```bash
./scripts/setup-aeneas-lean.sh    # once
./scripts/check-arm-sail.sh
```

The gate checks the generated model against `gen/SHA256SUMS`, rejects `sorry`/`admit`/
`native_decide`/`bv_decide`/`axiom`/`opaque`/`extern` in the proofs, builds them, checks
`#print axioms` for every theorem above, and runs `scripts/axiom-sweep.sh` over all of
`ArmSailProofs`.

To regenerate the model (needs an `opam` build of Sail at `e9e7eb31` and a checkout of
`sail-arm` at `329d5009`; see the header of `gen/gen.sh`):

```bash
SAIL_ARM=/path/to/sail-arm SAIL=/path/to/sail tools/arch-cosim/sail/gen/gen.sh
```

The output is byte-identical to the committed `ArmSailSimd/` files.
