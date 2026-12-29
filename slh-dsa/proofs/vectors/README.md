NIST ACVP test vectors for all twelve pure SLH-DSA parameter sets, extracted from
https://github.com/usnistgov/ACVP-Server (gen-val/json-files/SLH-DSA-{keyGen,sigGen,sigVer}-FIPS205/internalProjection.json).
One file per parameter set. The pre-hash (HashSLH-DSA) groups are dropped. Each file has 10 keyGen, 28 sigGen and 28 sigVer cases.
They are read by the executable FIPS 205 Lean specification test (`lean/SpecTest.lean`).
