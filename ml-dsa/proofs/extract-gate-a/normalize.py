"""Normalize source locations and type the operands of release MIR shifts."""
from pathlib import Path
import re
import sys

out = Path(sys.argv[1])
repo = str(Path(__file__).resolve().parents[3]) + "/"
if sorted(p.name for p in out.glob("*.lean")) != ["Funs.lean", "FunsExternal_Template.lean", "Types.lean"]:
    sys.exit("unexpected translation units")
for path in out.glob("*.lean"):
    text = path.read_text()
    text = re.sub(r"(Source: |macro invocation at: )'" + re.escape(repo), r"\1'<repo>/", text)
    text = re.sub(r"(Source: |macro invocation at: )'[^'\n]*?/registry/src/[^/]+/", r"\1'<cargo-registry>/", text)
    text = re.sub(r"(Source: |macro invocation at: )'[^'\n]*?/git/checkouts/[^/]+/[^/]+/", r"\1'<cargo-git>/", text)
    if path.name == "Funs.lean":
        # Release MIR retains the RHS type of a Rust shift. Aeneas's
        # wrapping_shl/shr bindings take U32, even for I32 literals or
        # Usize operands. Keep the low shift bits; reject inventory drift.
        text, literals = re.subn(
            r"(Std\.\w+\.wrapping_sh[lr] \w+ )(\d+)#i32\)", r"\1\2#u32)", text
        )
        text, widths = re.subn(
            r"(Std\.U32\.wrapping_shl 1#u32\s+)(typenum\.[\w.]+\.USIZE)\)",
            r"\1(UScalar.cast .U32 \2))", text,
        )
        text, offsets = re.subn(
            r"(Std\.U64\.wrapping_sh[lr] (?:lo|hi|1#u64) )(bits|i10|i13|i20)\)",
            r"\1(UScalar.cast .U32 \2))", text,
        )
        if (literals, widths, offsets) != (11, 4, 5):
            sys.exit(f"unexpected shift sites: {literals}, {widths}, {offsets}")
    path.write_text(text)
