"""Lean compatibility edits for monomorphized Charon + Aeneas output.

Keep every translated body. Expose unsupported signatures as parameters.
"""
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
root = Path(__file__).resolve().parents[3]
for name in ("Types", "Funs"):
    path = out / f"{name}.lean"
    src = path.read_text().replace(str(root) + "/", "<repo>/")
    src = re.sub(r"(Source: |macro invocation at: )'[^'\n]*?/registry/src/[^/]+/", r"\1'<cargo-registry>/", src)
    src = re.sub(r"(Source: |macro invocation at: )'[^'\n]*?/git/checkouts/[^/]+/[^/]+/", r"\1'<cargo-git>/", src)
    if re.search(r"\b(sorry|admit|axiom|opaque|native_decide|bv_decide|implemented_by|extern)\b", src):
        raise SystemExit(f"unexpected placeholder in {path}")
    path.write_text(src)

funs = out / "Funs.lean"
src = funs.read_text()
template = (out / "FunsExternal_Template.lean").read_text()
# Keep the Aeneas signatures of the untranslatable, monomorphized batch and
# backend calls. Thread them through their callers instead of assigning bodies.
fields = {}
for full, sig in re.findall(r"^axiom\s+((?:slh_dsa\.\S+|sponge_cursor\.SpongeCursor136\.\S+|keccak\.backends\.soft\.keccak_p))\s*:\s*(.+?)(?:\n\n|\Z)", template, re.M | re.S):
    short = full.removesuffix(".default").split(".")[-1]
    if short in fields or full not in src:
        raise SystemExit(f"duplicate or unused component: {full}")
    sig = " ".join(sig.split())
    if full.startswith("sponge_cursor."):
        # In the external template only, Aeneas omits the parentheses
        # around the function pointer. The generated closure binds this
        # as ONE argument and passes it unchanged, between state and slice.
        callback = "Array Std.U64 25#usize → Result (Array Std.U64 25#usize)"
        if (sig.count(callback) != 1 or
                src.count(f"{full} sc a tupled_args s") != 1 or
                src.count(f"(tupled_args : {callback})") != 2):
            raise SystemExit(f"changed cursor callback signature: {full}")
        sig = sig.replace(callback, f"({callback})")
    fields[short] = sig
    src = re.sub(re.escape(full) + r"(?![\w.])", "calls." + short, src)

expected = {"absorb_u64_le", "squeeze_read_u64_le", "keccak_p", "xmss_subtree", "xmss_node_bottom_up", "xmss_auth_path",
            "wots_sign", "wots_pk_from_sig", "wots_pk_gen_many",
            "fors_subtree", "fors_node_bottom_up", "fors_pk_from_sig",
            "f", "h", "h_1", "h_many", "prf_sk"}
if set(fields) != expected:
    raise SystemExit(f"changed SLH boundary: {set(fields) ^ expected}")

# Aeneas emits definitions in dependency order. A section variable is
# generalized by Lean precisely when used, including by a recursive body.
dependent = set()

def thread(m):
    head, fn, body = m.groups()
    body = re.sub(r"\b(?:slh_dsa|digest|shake|keccak)(?:\.\w+)+", lambda use:
                  use[0] + " calls" if use[0] in dependent else use[0], body)
    if re.search(r"\bcalls\b", body):
        dependent.add(fn)
    return head + fn + body

src = re.sub(r"^(def\s+)([\w.]+)(.+?)(?=\n\n|\Z)", thread, src, flags=re.M | re.S)
if not {"keygen", "sign", "precompute", "sign_cached"} <= dependent:
    raise SystemExit("missing call dependency on a public entrypoint")
params = "\n/-- Generated component signatures, with no assumed laws. -/\nstructure Calls where\n"
for fn, sig in sorted(fields.items()):
    params += f"  {fn} : {sig}\n"
ns = "namespace slh_dsa_gate_b\n"
src = src.replace(ns, ns + params + "\nvariable (calls : Calls)\n")

# Charon gives lookup_auth_and_root the type Option<(auth, root)>. The
# monomorphic Lean printer collapses a nested tuple argument to Unit.
# Restore just that result type; Aeneas already emitted the pair in both
# the return expression and the borrower's destructuring pattern.
if (src.count("Result (Option Unit)") != 1 or
        not re.search(r"\.lookup_auth_and_root\n[^=]+Result \(Option Unit\)", src) or
        "ok (some (auth1, root))" not in src or "let (auth, cached_root) := hit" not in src):
    raise SystemExit("unexpected cache lookup result type or tuple use")
src = src.replace("Result (Option Unit)",
                  "Result (Option ((Array (Array Std.U8 16#usize) 9#usize) × (Array Std.U8 16#usize)))")

# The mono backend drops FnOnce dictionaries. Reconnect each call to the
# actual generated closure in the caller's namespace, not a Lean predicate.
for caller in ("raw_try_sign_with_context", "try_sign_with_cache_and_context"):
    prefix, = re.findall(r"^def\n  (slh_dsa\.signing_key\.\w+\." + caller + r")$", src, re.M)
    start = src.index("\n  " + prefix + "\n")
    end = src.index("\n/--", start)
    body = src[start:end]
    operations = [("core.result.Result.map_err r ()", "closure"),
                  ("core.option.Option.is_some_and opt_rand ()", "closure_1")]
    if caller.startswith("try_"):
        operations.append(("core.result.Result.map_err r2 ()", "closure_2"))
    for call, closure in operations:
        fn, args = call.split(" ", 1)
        impl, = re.findall(r"^  (" + re.escape(prefix + "." + closure) +
                           r"\.Insts\.\w+\.call_once)$", src, re.M)
        if body.count(call) != 1:
            raise SystemExit(f"unexpected {caller} call: {call}")
        body = body.replace(call, f"{fn} ⟨{impl}⟩ {args}")
    src = src[:start] + body + src[end:]

# Use the same Mono equality and Result operations as the other mono calls.
src = src.replace("core.cmp.PartialEq.ne.trait_default", "Aeneas.Std.Mono.partial_eq_ne")
src = src.replace("core.result.Result.Insts.CoreOpsTry_traitTry.branch",
                  "core.result.Result.Insts.CoreOpsTry.branch")
src = src.replace("core.result.Result.unwrap r\n", "core.result.Result.unwrap Unit.Insts.CoreFmtDebug r\n")
src = re.sub(r"(?<!\.)\bshake\.Shake", "_root_.slh_dsa_gate_b.shake.Shake", src)
# Restore erased standard-library dictionaries/arguments. The mono backend lowered the
# only inclusive range's next to the half-open Mono helper.
start = src.index("(iter : core.ops.range.RangeInclusive Std.Usize)")
end = src.index("\n/--", start)
body = src[start:end]
if body.count("Aeneas.Std.Mono.range_next_usize iter") != 1:
    raise SystemExit("unexpected inclusive range translation")
body = body.replace("Aeneas.Std.Mono.range_next_usize iter",
                    "core.ops.range.RangeInclusive.Insts.CoreIterTraitsIteratorIterator.next "
                    "core.iter.range.StepUsize iter")
src = src[:start] + body + src[end:]
for call, resolved in {
    "alloc.vec.VecVecArrayU816.mono_len self.layer_trees": "ok (alloc.vec.Vec.len self.layer_trees)",
    "alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref_1": "alloc.vec.Vec.as_slice",
    "alloc.vec.Vec.Insts.CoreOpsDerefDeref.deref": "alloc.vec.Vec.as_slice",
    "core.slice.Slice.get s k": "core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice _) s k",
    "core.slice.Slice.get s1": "core.slice.Slice.get (core.slice.index.SliceIndexRangeUsizeSlice _) s1",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch_1": "optionBranch",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch_2": "optionBranch",
    "core.option.Option.Insts.CoreOpsTry_traitTry.branch": "optionBranch",
    "core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual": "optionResidual",
    "alloc.vec.VecVecArrayU816.mono_push": "alloc.vec.Vec.push",
    "alloc.vec.Vec.Insts.CoreOpsIndexIndexMutRangeUsize.index_mut":
        "alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice _)",
    "alloc.vec.Vec.with_capacity layers": "alloc.vec.Vec.with_capacity (alloc.vec.Vec (Array Std.U8 16#usize)) layers",
    "alloc.vec.from_elem a total_nodes": "alloc.vec.from_elem cloneBlock a total_nodes",
    "core.fmt.rt.Argument.new_display": "core.fmt.rt.Argument.new_display ⟨core.fmt.num.imp.DisplayUsize.fmt⟩",
}.items():
    if call not in src:
        raise SystemExit(f"missing library call: {call}")
    src = src.replace(call, resolved)
funs.write_text(src)
