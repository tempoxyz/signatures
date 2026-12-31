"""Normalize only source-location comments from Aeneas."""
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
    path.write_text(text)
