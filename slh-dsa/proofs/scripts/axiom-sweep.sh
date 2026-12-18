#!/usr/bin/env bash
# Axiom sweep: every declaration of the listed libraries of a Lean workspace may depend only on
# propext, Classical.choice and Quot.sound. Imports every module of those libraries (so
# declarations outside the headline files are covered too), collects the axioms of each
# declaration with one shared cache, and fails on any other axiom. Run after the workspace
# is built.
# usage: scripts/axiom-sweep.sh <workspace-dir> <srcDir:Lib> [<srcDir:Lib> ...]
#   e.g. scripts/axiom-sweep.sh security .:Link .:Reduction ../lean:Spec ../lean:Slhdsa
set -euo pipefail
ws=${1:?usage: $0 <workspace> <srcDir:Lib>...}; shift
cd "$(dirname "$0")/../$ws"
export PATH="$HOME/.elan/bin:$PATH"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
roots=()
{
  echo "import Lean"
  for spec in "$@"; do
    src=${spec%%:*}; lib=${spec##*:}
    roots+=("$lib")
    { [ -f "$src/$lib.lean" ] && echo "$src/$lib.lean"; find "$src/$lib" -name '*.lean' 2>/dev/null; } |
      sed -e "s|^$src/||" -e 's|\.lean$||' -e 's|/|.|g' | sort -u | sed 's/^/import /'
  done
} > "$out/Sweep.lean"
modules=$(grep -c '^import ' "$out/Sweep.lean")
# shellcheck disable=SC2046
lake build $(grep '^import ' "$out/Sweep.lean" | grep -vx 'import Lean' | sed 's/^import //') > "$out/build.log" 2>&1 ||
  { grep -E -A20 '^error' "$out/build.log" | head -100; exit 1; }
cat >> "$out/Sweep.lean" <<EOL

open Lean in
partial def sweepAxioms (env : Environment) (c : Name) : StateM (NameMap NameSet) NameSet := do
  if let some r := (← get).find? c then return r
  modify (·.insert c {})
  let ofExpr (e : Expr) : StateM (NameMap NameSet) NameSet :=
    e.getUsedConstants.foldlM (init := {}) fun acc d => do
      return acc ++ (← sweepAxioms env d)
  let r ← match env.find? c with
    | some (.axiomInfo v) => return (← ofExpr v.type).insert c
    | some (.defnInfo v) => return (← ofExpr v.type) ++ (← ofExpr v.value)
    | some (.thmInfo v) => return (← ofExpr v.type) ++ (← ofExpr v.value)
    | some (.opaqueInfo v) => return (← ofExpr v.type) ++ (← ofExpr v.value)
    | some (.inductInfo v) => v.ctors.foldlM (init := ← ofExpr v.type) fun acc k => do
        return acc ++ (← sweepAxioms env k)
    | some (.ctorInfo v) => ofExpr v.type
    | some (.recInfo v) => ofExpr v.type
    | _ => pure {}
  modify (·.insert c r)
  return r

open Lean Elab Command in
run_cmd liftCoreM do
  let env := (← getEnv).setExporting false
  let roots : List Name := [$(printf '`%s, ' "${roots[@]}" | sed 's/, $//')]
  let ours (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => roots.any (·.isPrefixOf env.header.moduleNames[idx]!)
    | none => false
  let names := env.constants.map₁.fold (init := #[]) fun acc n _ => if ours n then acc.push n else acc
  let standard : List Name := [\`propext, \`Classical.choice, \`Quot.sound]
  let bad := (names.foldlM (init := #[]) fun (bad : Array (Name × Array Name)) n => do
      let extra := (← sweepAxioms env n).toList.toArray.filter (· ∉ standard)
      return if extra.isEmpty then bad else bad.push (n, extra)).run' {} |>.run
  IO.println s!"axiom sweep: {names.size} declarations in $modules modules"
  unless bad.isEmpty do
    for (n, axs) in bad[:50] do IO.println s!"  {n}: {axs}"
    throwError "axiom sweep: {bad.size} declarations depend on non-standard axioms"
  IO.println "axiom sweep: ok"
EOL
cp "$out/Sweep.lean" "${SWEEP_KEEP:-/dev/null}" 2>/dev/null || true
LEAN_ABORT_ON_PANIC=1 lake env lean "$out/Sweep.lean"
