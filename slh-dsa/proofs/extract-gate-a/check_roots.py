"""Check the release probe's production bodies and spans, without editing LLBC."""
import json
from pathlib import Path
import sys

src = Path(__file__).resolve().parents[2] / "src"
required = {
    "verify": {"try_verify_with_context", "fors_pk_from_sig", "f_many", "h_many", "f_chains"},
    "batch": {"verify_batch_each", "verify_shake_batch_each", "run_group"},
    "batch_with_context": {"verify_batch_each_with_context", "verify_shake_batch_each", "run_group"},
    "keygen": {"slh_keygen_internal", "xmss_subtree", "wots_pk_gen_many", "f_chains", "t_many"},
    "sign": {"try_sign_with_context", "fors_pk_from_sig", "f_many", "h_many", "f_chains"},
    "parallel_sign": {"try_sign_parallel_with_context", "run_job", "fors_pk_from_sig"},
}[sys.argv[2]]
with Path(sys.argv[1]).open() as f:
    crate = json.load(f)["translated"]

found = set()
for decl in crate["fun_decls"]:
    if not decl:
        continue
    meta = decl["item_meta"]
    names = [part["Ident"][0] for part in meta["name"] if "Ident" in part]
    if not names or names[0] != "slh_dsa" or names[-1] not in required:
        continue
    name = names[-1]
    span = meta["span"]["Untagged"]["data"]
    path = Path(crate["files"][span["file_id"]]["name"]["Local"]).resolve()
    if not path.is_relative_to(src) or "Structured" not in (decl["body"] or {}):
        sys.exit(f"missing production body: {name} ({path})")
    if name not in found:
        print(f"{name}: slh-dsa/src/{path.relative_to(src)}:{span['beg']['line']}")
    found.add(name)
if required - found:
    sys.exit(f"missing release functions: {sorted(required - found)}")
