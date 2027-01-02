#!/bin/bash
# Upstream/ is staged for VCVio: every module imports only Mathlib, VCVio and Upstream, has a module
# docstring, stays under 1500 lines and sets no heartbeat or instance-synthesis limit; Upstream.lean
# imports every module.
set -u
cd "$(dirname "$0")/.."
python3 -I - <<'EOP'
import os, re, sys
ok = True
files = ["Upstream.lean"] + sorted(os.path.join(r, f) for r, _, fs in os.walk("Upstream")
                                  for f in fs if f.endswith(".lean"))
imports = lambda t: re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(\S+)", t, re.M)
for f in files:
    t = open(f).read()
    for i in imports(t):
        if i.split(".")[0] not in ("Mathlib", "VCVio", "Upstream"):
            print(f"FAIL: {f} imports {i}"); ok = False
    if "/-!" not in t:
        print(f"FAIL: {f} has no module docstring"); ok = False
    n = t.count("\n")
    if n > 1500:
        print(f"FAIL: {f} has {n} lines"); ok = False
    if re.search(r"set_option\s+(maxHeartbeats|synthInstance)", t):
        print(f"FAIL: {f} sets a heartbeat or synthInstance limit"); ok = False
mods = sorted(f[:-5].replace("/", ".") for f in files[1:])
missing = sorted(set(mods) - set(imports(open("Upstream.lean").read())))
if missing:
    print("FAIL: Upstream.lean does not import", missing); ok = False
if ok:
    print(f"Upstream: {len(mods)} modules, all imported by Upstream.lean; imports only Mathlib, VCVio, "
          "Upstream; docstrings, under 1500 lines, no heartbeat or synthInstance options")
sys.exit(0 if ok else 1)
EOP
