"""Restore the declaration order for nested Vec type arguments in mono LLBC.

Charon emits the inner Vec declaration but can omit it from ordered_decls
when it is referenced only in a PeInstantiated binder. Aeneas then has no
Lean name for it. Also give the foreign (bodyless) Vec::push and Vec::len distinct symbols so Aeneas
does not filter already-erased generic arguments. normalize.py binds this
pair to the Aeneas standard library. No bodies are changed.
"""
import json
from pathlib import Path
import sys

path = Path(sys.argv[1])
doc = json.loads(path.read_bytes())
crate = doc["translated"]
order = crate["ordered_decls"]
known = set()
for group in order:
    if "Type" in group:
        item = group["Type"]
        known.update([item["NonRec"]] if "NonRec" in item else item["Rec"])

missing = []
for decl in crate["type_decls"]:
    if not decl or decl["def_id"] in known:
        continue
    name = decl["item_meta"]["name"]
    if [part.get("Ident", [None])[0] for part in name] == ["alloc", "vec", "Vec", None]:
        missing.append({"Type": {"NonRec": decl["def_id"]}})
order[:0] = missing

for decl in crate["fun_decls"]:
    if not decl:
        continue
    name = decl["item_meta"]["name"]
    parts = [part.get("Ident", [None])[0] for part in name]
    if parts in (["alloc", "vec", None, method, None] for method in ("push", "len")):
        if decl["body"] != "Opaque":
            raise SystemExit("expected a library Vec method declaration without a body")
        name[3]["Ident"][0] = "mono_" + parts[3]
path.write_text(json.dumps(doc, separators=(",", ":")))
