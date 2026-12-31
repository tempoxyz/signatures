# ML-DSA x86-64 Binary Verification (`lean-bin-x86/`)

Reproducible, fail-closed x86-64 machine-code verification for ML-DSA kernels using
[Janus](https://github.com/Giulio2002/Janus) (Lean `v4.34.1`).

## Suites

- `mldsa-ntt-x86/`: Freestanding `no_std` x86-64 ELF fixture compiling ML-DSA's
  Montgomery reduction (`module_lattice::montgomery::montgomery_reduce::<BaseField>`),
  Cooley-Tukey NTT butterfly, and `BaseField::reduce` (`q = 8380417`).
  Proves `MldsaX86.mldsa_butterfly_correct` and `MldsaX86.mldsa_butterfly_nonvacuous`
  directly over the 73-byte ELF machine code.

## Running

```bash
./setup-janus.sh
python3 -I mldsa-ntt-x86/check.py
```
