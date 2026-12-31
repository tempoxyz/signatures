"""Keep complete Aeneas declarations for the extracted Gate B roots."""
from pathlib import Path
import re
import sys

tmp, out = map(Path, sys.argv[1:])
repo = Path(__file__).resolve().parents[3]
scalar, hints = (tmp / p / "out" for p in ("scalar", "hints"))


def write(name, data):
    data = data.replace(str(repo) + "/", "<repo>/")
    data = re.sub(r"'[^'\n]*/registry/src/[^/]+/", "'<cargo-registry>/", data)
    data = re.sub(r"'[^'\n]*/git/checkouts/[^/]+/[^/]+/", "'<cargo-git>/", data)
    (tmp / name).write_text(data)


# The template inventory must exactly match the transparent primitive bindings.
template = (scalar / "FunsExternal_Template.lean").read_text()
required = re.findall(r"^axiom\s+(\S+)", template, re.M)
provided = re.findall(r"^def\s+(\S+)", (out / "FunsExternal.lean").read_text(), re.M)
if sorted(required) != sorted(provided):
    sys.exit(f"Primitive bindings changed: {required} vs {provided}")

write("Types.lean", (scalar / "Types.lean").read_text())
funs = (scalar / "Funs.lean").read_text()
# Aeneas emits the signed source literal in four checked right shifts.
# Its wrapping_shr primitive takes U32. Preserve the preceding check and
# use the same lossless conversion as its operand, not a new shift body.
funs, count = re.subn(r"(Std\.U32\.wrapping_shr\s+[\w.]+ )1#i32\)",
                      r"\g<1>(IScalar.hcast .U32 1#i32))", funs)
if count != 4:
    sys.exit(f"Unexpected wrapping_shr sites: {count}")
write("Funs.lean", funs)


def select(file, pattern, expected):
    """Include entire declaration blocks, including attributes and source locations."""
    chunks = re.split(r"(?m)(?=^/-- \[)", (hints / file).read_text())
    found = []
    for block in chunks:
        m = re.search(r"^(?:structure|def) (\S+)", block, re.M)
        if m and re.fullmatch(pattern, m[1]):
            found.append(block)
    if len(found) != expected:
        sys.exit(f"Unexpected {file} hint slice: {len(found)} declarations, expected {expected}")
    return "".join(found)


# Signature::encode instantiates the private Hint::bit_pack for each parameter
# set. Its z encoder and concatenation are not dependencies of the hint packer.
header = (hints / "Types.lean").read_text().split("/-- [", 1)[0]
types = select("Types.lean", r"module_lattice\.maybe_box\.MaybeBox_[345]|ml_dsa\.hint\.Hint(?:_[12])?", 6)
functions = select("Funs.lean", (
    r"typenum\.uint\.UInt_(?:119|123|5)\.Insts\.TypenumMarker_traitsUnsigned\.USIZE|"
    r"typenum\.uint\.UInt_(?:9|21|33)\.Insts\.TypenumMarker_traitsUnsigned\.U8|"
    r"U8\.Insts\.Module_latticeTruncateTruncateUsize\.truncate|"
    r"module_lattice\.maybe_box\.MaybeBox_[345]\.Insts\.CoreOpsDerefDeref\.deref|"
    r"ml_dsa\.hint\..*\.bit_pack\S*"
), 25)
write("Hints.lean", header + types + functions + "end ml_dsa_extract_gate_b\n")
