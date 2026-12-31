"""Select an open, type-checked module from the full Aeneas translation.

Keep declaration bodies and derive the boundary signatures from this translation.
No lower-level function implementation is provided here. Hashes include the full
translation and both primitive templates, including declarations outside the slice.
"""
import hashlib
import re
import sys
from pathlib import Path

src = Path(sys.argv[1])
dest = Path(sys.argv[2])
repo = Path(__file__).resolve().parents[3]


def read(name):
    data = (src / (name + '.lean')).read_text()
    data = data.replace(str(repo) + "/", "<repo>/")
    data = re.sub(r"'[^'\n]*/registry/src/[^/]+/", "'<cargo-registry>/", data)
    data = re.sub(r"'[^'\n]*/git/checkouts/[^/]+/[^/]+/", "'<cargo-git>/", data)
    return data


def blocks(name):
    got = {}
    for block in re.split(r"(?m)(?=^/-- \[)", read(name).split('end ml_dsa_extract_gate_b')[0]):
        m = re.search(r'^(?:def|structure|inductive|axiom)\s+(\S+)', block, re.M)
        if m:
            if m[1] in got:
                raise ValueError(m[1])
            got[m[1]] = block
    return got


types = blocks('Types')
defs = blocks('Funs')
foreign = blocks('FunsExternal_Template')
selected = {n for n in defs if re.fullmatch(
    r'(?:keygen|sign|sign_internal)(?:65|87)?|'
    r'ml_dsa\.signing\.(?:ExpandedSigningKey|SigningKey)\w+\.(?:from_seed|sign_internal|raw_sign_mu|try_raw_sign_mu\S*|raw_sign_deterministic|sign_deterministic)|'
    r'ml_dsa\.sampling\.(?:expand_a|expand_s_pair|expand_mask|MaskPool)\S*|'
    r'ml_dsa\.(?:MuBuilder|signing\.steps|crypto\.ShakeState\w*)\.\S+|'
    r'ml_dsa\.sampling\.sample_in_ball\S*|'
    r'ml_dsa\.signing\.signing_nonces\S*|'
    r'ml_dsa\.algebra\.BaseField\.Insts\.Module_latticeAlgebraField\.(?:Q|small_reduce)|'
    r'module_lattice\.algebra\.ElemBaseField\.new|'
    r'module_lattice\.algebra\.Elem\.Insts\.CoreOpsArithSubElemBaseField\.sub|'
    r'signature\.error\.Error\.\S+|'
    r'module_lattice\.maybe_box\.\S+\.(?:deref_mut|deref|new)|'
    r'module_lattice\.algebra\.(?:Ntt)?(?:Polynomial|Vector)(?:_\d+)?\.Insts\.CoreDefaultDefault\.default|'
    r'U(?:8|16)\.Insts\.Module_latticeTruncateTruncateUsize\.truncate', n)}


def used(code):
    return set(re.findall(r'[\w.]+', code))


def after(block):
    return re.split(r'^(?:def|structure|inductive|axiom)\s+\S+', block, flags=re.M)[1]


while True:
    refs = set.union(*(used(after(defs[n])) for n in selected))
    linked = {n for n in refs.intersection(defs) if n.startswith(('typenum.', 'ml_dsa.param.ParameterSet.')) or
              re.search(r'\.(?:TAU|BETA|GAMMA[12]_MINUS_BETA)(?:_\d+)?$', n)}
    if linked <= selected:
        break
    selected.update(linked)

callees = sorted((refs & (defs.keys() | foreign.keys())) - selected)
# The open boundary must not silently grow or swallow an entry point.
required = {f'ml_dsa.signing.{name}{suffix}MlDsa{param}.{method}'
            for param, suffix in [('44', ''), ('65', '_1'), ('87', '_2')]
            for name, method in [('SigningKey', 'from_seed'),
                                 ('ExpandedSigningKey', 'sign_internal'),
                                 ('ExpandedSigningKey', 'sign_deterministic'),
                                 ('ExpandedSigningKey', 'try_raw_sign_mu_loop.body')]}
if not required <= selected or len(callees) != 73:
    sys.exit(f'Unexpected entry slice: missing {required - selected}, {len(callees)} callees')
fields = []
aliases = []
for i, n in enumerate(callees):
    sig = ' '.join(after((foreign | defs)[n]).split(':=', 1)[0].split())
    fields.append(f'  /-- {n} -/\n  f{i} {sig}\n')
    aliases.append(f'abbrev {n} := calls.f{i}\n')

body = ''.join(b for n, b in defs.items() if n in selected)
# Charon drops the trait witness in monomorphic mode. Aeneas's trait_default
# ignores this witness and delegates verbatim to the two-argument default.
if body.count("core.iter.traits.iterator.Iterator.step_by.trait_default") != 3:
    sys.exit("Unexpected step_by call sites")
body = body.replace("core.iter.traits.iterator.Iterator.step_by.trait_default",
                    "core.iter.traits.iterator.Iterator.step_by.default")
types_used = used(body + ''.join(fields)) & types.keys()
while True:
    extra = used(''.join(types[n] for n in types_used)) & types.keys()
    if extra <= types_used:
        break
    types_used.update(extra)
# Aeneas's discriminant attribute creates a root instance for Eta. Share
# the identical scalar-pass type rather than creating a duplicate instance.
eta = "ml_dsa.param.Eta"
if types[eta].strip() not in (dest.parent / 'Types.lean').read_text():
    sys.exit("Inconsistent Eta declarations across the scalar and entry passes")
types_used.remove(eta)
body = body.replace(eta, 'ml_dsa_extract_gate_b.' + eta)
type_body = ''.join(b for n, b in types.items() if n in types_used)
header = read("Funs").split("namespace ml_dsa_extract_gate_b", 1)[0]
header = re.sub(r'^public import MlDsaExtractGateB\.\S+\n', '', header, flags=re.M)
header = header.replace("public import Aeneas", "public import Aeneas\npublic import MlDsaExtractGateB.Types")
for file in ["Types", "Funs", "TypesExternal_Template", "FunsExternal_Template"]:
    data = read(file)
    if file in ("Types", "Funs") and re.search(
        r"\b(sorry|admit|axiom|opaque|native_decide|bv_decide|implemented_by|extern)\b", data
    ):
        sys.exit(f"Incomplete top-level extraction in {file}")
    header += f"-- Full normalized {file}.lean SHA-256: {hashlib.sha256(data.encode()).hexdigest()}\n"

# Also detect edits inside the filtered lane adapters. This pin is a drift
# check on the Rust source, not evidence of semantic equivalence.
parallel = "ml-dsa/src/sampling/parallel.rs"
header += f"-- {parallel} SHA-256: {hashlib.sha256((repo / parallel).read_bytes()).hexdigest()}\n"

s = header + """
namespace ml_dsa_gate_b_entry

-- This is an open module, not an executable implementation of its callees.
-- The class parameters are arbitrary types and functions, without laws.
set_option linter.concreteInstances false
class Cursor where
  carrier : Type

variable [cursor : Cursor]
abbrev sponge_cursor.SpongeCursor := cursor.carrier

""" + type_body + """
class Callees where
""" + ''.join(fields) + """
variable [calls : Callees]
""" + ''.join(aliases) + '\n' + body + 'end ml_dsa_gate_b_entry\n'
dest.write_text(s)
