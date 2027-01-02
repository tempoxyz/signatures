#!/bin/sh
# Run each CI category separately so an empty category fails on its own.
set -eu
for category in ml-dsa-keygen ml-dsa-siggen ml-dsa-sigver slh-dsa-sigver; do
    proofs/acvp-kat/.lake/build/bin/fips-acvp-kat --root . --only "$category"
done
