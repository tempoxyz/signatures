#!/bin/sh
# Verify forbidden tokens, headline theorem proofs/axioms (via leanexport + lake check
# --from-export --paranoid over an explicit theorem manifest), and executable spec/wrapper
# tests for a Lean workspace (lean or lean-hw) after build-all-lean.sh has built its modules.
set -eu
ws=${1:?usage: $0 lean|lean-hw}
cd "$(dirname "$0")/.."
export PATH="$HOME/.elan/bin:$PATH"

tmpdir=$(mktemp -d)
trap 'rm -rf "$tmpdir"' EXIT

emit_ci_error() {
  title=$1
  log_file=$2
  if [ "${GITHUB_ACTIONS:-}" = "true" ]; then
    python3 -I - "$title" "$log_file" <<'PY'
import sys

title, path = sys.argv[1], sys.argv[2]
with open(path, encoding="utf-8", errors="replace") as fh:
    text = fh.read().strip()
if len(text) > 3500:
    text = text[:1500] + "\n...[truncated]...\n" + text[-1500:]
esc = text.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
print(f"::error title={title}::{esc}")
PY
  fi
}

# Export every expected headline theorem with leanexport (reading built .oleans without
# elaborating code in the audited environment), verify the manifest theorems and constructive
# axiom bounds directly from the NDJSON export, and replay the export through all bundled
# kernels via lake check --from-export --paranoid.
verify_headline_axioms() {
  dir=$1
  manifest="scripts/lean-headline-theorems.txt"
  export_file="$tmpdir/export-$dir.ndjson"
  constructive_export="$tmpdir/export-$dir-constructive.ndjson"
  py_log="$tmpdir/export-$dir.log"
  check_log="$tmpdir/check-$dir.log"

  py_rc=0
  python3 -I - "$dir" "$manifest" "$export_file" "$constructive_export" >"$py_log" 2>&1 <<'PY' || py_rc=$?
import json, os, re, subprocess, sys

ws, manifest_path, export_path, constructive_path = sys.argv[1:5]
name_re = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(\.[A-Za-z_][A-Za-z0-9_']*)*$")

def name_tuple(dotted):
    return tuple(("str", part) for part in dotted.split("."))

def format_name(parts):
    out = []
    for kind, val in parts:
        if kind == "str":
            out.append(f"«{val}»" if "." in val else val)
        else:
            out.append(str(val))
    return ".".join(out)

imports = [
    "Slhdsa.Theorems",
    "Slhdsa.ApiTheorems",
    "Slhdsa.EncodingTheorems",
    "Slhdsa.Compat128",
    "Slhdsa.AdapterTheorems",
    "Ct.Theorems",
    "Ct.ShakeEncoding",
    "Ct.ShakeSets",
    "Ct.Sets.Sha2_128s",
    "Ct.Sets.Sha2_128f",
    "Ct.Sets.Sha2_192s",
    "Ct.Sets.Sha2_192f",
    "Ct.Sets.Sha2_256s",
    "Ct.Sets.Sha2_256f",
]
if ws == "lean-hw":
    imports += [
        "Slhdsa.Proofs.ChainTop",
        "Slhdsa.Proofs.CompressTop",
        "Slhdsa.Proofs.Compress512Top",
    ]

standard, constructive = [], []
with open(manifest_path, encoding="utf-8") as fh:
    for lineno, raw in enumerate(fh, 1):
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        parts = line.split()
        if len(parts) != 2 or parts[0] not in ("common", "hw", "hw-constructive") or not name_re.match(parts[1]):
            sys.exit(f"{manifest_path}:{lineno}: invalid entry: {raw.rstrip()}")
        scope, name = parts
        if scope == "common":
            standard.append(name)
        elif ws == "lean-hw" and scope == "hw":
            standard.append(name)
        elif ws == "lean-hw" and scope == "hw-constructive":
            constructive.append(name)

if not standard:
    sys.exit(f"{manifest_path}: no theorems loaded for {ws}")
if ws == "lean-hw" and not constructive:
    sys.exit(f"{manifest_path}: no hw-constructive theorems loaded for {ws}")

def run_export(decls, out_path):
    env = os.environ.copy()
    env["LEAN_ABORT_ON_PANIC"] = "1"
    cmd = ["lake", "env", "leanexport", *imports, "--", *decls]
    with open(out_path, "wb") as out_fh:
        res = subprocess.run(cmd, cwd=ws, env=env, stdout=out_fh, stderr=subprocess.PIPE)
    if res.returncode != 0:
        sys.stderr.write(res.stderr.decode("utf-8", errors="replace"))
        sys.exit(f"leanexport FAILED for {ws} (rc={res.returncode})")

def verify_export(path, expected_theorems, allowed_axioms):
    names = {0: ()}
    theorems = set()
    axioms = set()
    with open(path, encoding="utf-8") as fh:
        for raw in fh:
            if '"in":' not in raw and not raw.startswith(('{"thm":', '{"axiom":')):
                continue
            obj = json.loads(raw)
            if "in" in obj:
                idx = obj["in"]
                if "str" in obj:
                    names[idx] = names[obj["str"]["pre"]] + (("str", obj["str"]["str"]),)
                elif "num" in obj:
                    names[idx] = names[obj["num"]["pre"]] + (("num", obj["num"]["i"]),)
            elif "thm" in obj:
                theorems.add(names[obj["thm"]["name"]])
            elif "axiom" in obj:
                axioms.add(names[obj["axiom"]["name"]])

    missing = [t for t in expected_theorems if name_tuple(t) not in theorems]
    if missing:
        sys.exit(f"{ws}: missing or non-theorem headline declarations in export: {missing[:10]}")
    allowed = {name_tuple(a) for a in allowed_axioms}
    unexpected = sorted(format_name(a) for a in axioms - allowed)
    if unexpected:
        sys.exit(f"{ws}: unexpected axioms in export ({path}): {unexpected}")

all_decls = standard + constructive
print(f"{ws}: exporting {len(standard)} standard + {len(constructive)} constructive headline theorems")
run_export(all_decls, export_path)
verify_export(export_path, all_decls, {"propext", "Classical.choice", "Quot.sound"})

if constructive:
    run_export(constructive, constructive_path)
    verify_export(constructive_path, constructive, {"propext", "Quot.sound"})
PY
  cat "$py_log"
  if [ "$py_rc" -ne 0 ]; then
    emit_ci_error "leanexport/verify_export ($dir rc=$py_rc)" "$py_log"
    exit "$py_rc"
  fi

  check_rc=0
  (cd "$dir" && lake check --from-export "$export_file" --paranoid) >"$check_log" 2>&1 || check_rc=$?
  cat "$check_log"
  if [ "$check_rc" -ne 0 ]; then
    emit_ci_error "lake check --from-export --paranoid ($dir rc=$check_rc)" "$check_log"
    exit "$check_rc"
  fi
  echo "$dir: all headline theorems verified ok (lake check --from-export --paranoid)"
}

case "$ws" in
  lean)
    if ls lean/Slhdsa | grep -q External; then
      echo "FOUND opaque/external declarations in lean/Slhdsa" >&2; exit 1
    fi
    if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean/Slhdsa/Funs.lean lean/Slhdsa/Types.lean; then
      echo "FOUND an axiom or opaque declaration in the extraction" >&2; exit 1
    fi
    if grep -rnwE "sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC" lean/Slhdsa lean/Spec lean/ProofCommon lean/Spec.lean lean/ProofCommon.lean lean/Slhdsa.lean       || grep -rnE "^[[:space:]]*(axiom|opaque) " lean/Slhdsa lean/Spec lean/ProofCommon; then
      echo "FOUND forbidden token in lean proofs" >&2; exit 1
    fi
    if grep -RnwE "sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC" lean/Ct lean/Ct.lean       || grep -RnE "^[[:space:]]*(axiom|opaque) " lean/Ct lean/Ct.lean; then
      echo "FOUND forbidden token in lean/Ct proofs" >&2; exit 1
    fi
    ./scripts/kernel-bypass-ban.sh lean/ProofCommon lean/ProofCommon.lean
    ./scripts/axiom-sweep.sh lean .:ProofCommon

    verify_headline_axioms lean

    (cd lean && lake build spectest)
    tmp_vectors="$tmpdir/vectors.json"
    for invalid in '{}' '{"sigVer":[]}' '{"sigVer":[{},{}]}'; do
      printf '%s\n' "$invalid" > "$tmp_vectors"
      if (cd lean && .lake/build/bin/spectest 128f ver "$tmp_vectors") >/dev/null 2>&1; then
        echo "spec test accepted malformed vectors" >&2; exit 1
      fi
    done
    spec_pids=""
    for s in 128s 128f 192s 192f 256s 256f shake-128s shake-128f shake-192s shake-192f shake-256s shake-256f; do
      (cd lean && .lake/build/bin/spectest "$s" ver) &
      spec_pids="$spec_pids $!"
    done
    spec_fail=0
    for pid in $spec_pids; do wait "$pid" || spec_fail=1; done
    [ "$spec_fail" -eq 0 ] || { echo "spec test FAILED" >&2; exit 1; }
    ;;

  lean-hw)
    if grep -nE "^(axiom|opaque|noncomputable opaque)|sorry" lean-hw/Slhdsa/Funs.lean lean-hw/Slhdsa/Types.lean; then
      echo "FOUND an axiom or opaque declaration in the hw-sha2 extraction" >&2; exit 1
    fi
    hwsrc=$(find -L lean-hw/Slhdsa lean-hw/Slhdsa.lean lean-hw/ArmTest.lean -name '*.lean')
    # shellcheck disable=SC2086
    if grep -nwE "sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC" $hwsrc lean-hw/Arm.lean       || grep -nE "^[[:space:]]*(axiom|opaque) " $hwsrc       || grep -nE "^[[:space:]]*axiom " lean-hw/Arm.lean; then
      echo "FOUND forbidden token in lean-hw proofs" >&2; exit 1
    fi
    if grep -RnwE "sorry|sorryAx|admit|native_decide|bv_decide|ofReduceBool|skipKernelTC" lean-hw/Ct lean-hw/Ct.lean lean-hw/CoreArchBridge lean-hw/CoreArchBridge.lean \
       || grep -RnE "^[[:space:]]*(axiom|opaque) " lean-hw/Ct lean-hw/Ct.lean lean-hw/CoreArchBridge lean-hw/CoreArchBridge.lean; then
      echo "FOUND forbidden token in lean-hw/Ct or CoreArchBridge proofs" >&2; exit 1
    fi
    ./scripts/kernel-bypass-ban.sh lean-hw/CoreArchBridge lean-hw/CoreArchBridge.lean
    ./scripts/axiom-sweep.sh lean-hw .:CoreArchBridge

    verify_headline_axioms lean-hw

    (cd lean-hw && lake build Keccakasm.ReleaseWitness Slhdsa.Proofs.Hw.Wrappers Slhdsa.Proofs.Hw512.Wrappers       && lake env lean --run ArmTest.lean ../vectors/arm-wrappers.txt)
    ;;

  *)
    echo "usage: $0 lean|lean-hw" >&2
    exit 2
    ;;
esac
