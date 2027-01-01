#!/usr/bin/env python3
"""Replay Gate A decoder witnesses, Spec examples and isolated subject mutations after lake build."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent.parent
DECODERS = {
    "ml-dsa": "MlDsaGateA.DecodeStrict.decode_strict",
    "slh-dsa": "SlhDsaGateA.Wire.Shake.decode_strict",
}


def check_span(crate, source, span):
    path, lines = span["file"], span["lines"]
    if not re.fullmatch(rf"{crate}/src/(?:\w+/)*\w+\.rs", path):
        raise ValueError(f"invalid Rust path: {path}")
    if f"Source: '<repo>/{path}', lines {lines}\n" not in source:
        raise ValueError(f"missing extracted source: {path}:{lines}")
    row, start, end_row, end = map(int, re.split("[:-]", lines))
    rust = (ROOT / path).read_text().splitlines()
    if not (1 <= row == end_row <= len(rust) and 0 <= start < end <= len(rust[row - 1])
            and rust[row - 1][start:end] == span["declaration"]):
        raise ValueError(f"stale declaration: {path}:{lines}")


def check_mutation(project, module, source, kill):
    # Shadow only Funs in a private Lean search path. The normal gate has
    # already compiled the same proof against the unmodified decoder.
    subject = kill["subject"]
    start = source.index(subject + "\n  (")
    end = source.index("/--", start)
    body = source[start:end]
    before, after = kill["before"], kill["after"]
    if body.count(before) != 1 or before == after:
        raise ValueError(f"invalid mutation of {subject}")
    proof = Path(module) / (kill["proof"] + ".lean")
    text = (project / proof).read_text()
    begin = text.index("theorem " + kill["lemma"] + " ")
    finish = text.index("\n\n", begin)
    first, last = (text.count("\n", 0, pos) + 1 for pos in (begin, finish))
    search = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=project, text=True)
    with tempfile.TemporaryDirectory() as tmp:
        shadow = Path(tmp) / module
        shadow.mkdir()
        for f in (project / ".lake/build/lib/lean" / module).iterdir():
            if not f.name.startswith("Funs."):
                (shadow / f.name).symlink_to(f)
        src = shadow / "Funs.lean"
        src.write_text(source[:start] + body.replace(before, after) + source[end:])
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + search.strip())
        subprocess.run(["lean", "-R", tmp, "-o", shadow / "Funs.olean", src], cwd=project, env=env, check=True)
        result = subprocess.run(["lean", proof], cwd=project, env=env, text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # A malformed mutant, import failure or unrelated build error is not a kill.
    error = re.search(rf"^{re.escape(str(proof))}:(\d+):\d+: error: {re.escape(kill['diagnostic'])}",
                      result.stdout, re.M)
    if result.returncode != 1 or not error or not first <= int(error[1]) <= last:
        raise SystemExit(f"FAIL: expected proof failure in {kill['lemma']}\n{result.stdout}")
    print(f"PASS mutation: {subject} rejected by {kill['lemma']} ({error[0]})")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("crate", choices=DECODERS)
    args = parser.parse_args()
    project = ROOT / args.crate / "proofs/lean-gate-a"
    name = DECODERS[args.crate]
    module = name.split(".")[0]
    pins = json.loads((project / "statements.json").read_text())
    data = pins["theorem_metadata"][name]
    source = (project / module / "Funs.lean").read_text()
    if not data["source_span"] or data["mutation_kill"]["subject"] not in pins["theorems"][name]:
        raise ValueError(f"missing decoder source or subject for {name}")
    for span in data["source_span"]:
        check_span(args.crate, source, span)
    script = f"""import {module}
open Aeneas Aeneas.Std
example := @{name} {data['witness']}
#guard ({data['examples']['accept']})
#guard ({data['examples']['reject']})
"""
    subprocess.run(["lake", "env", "lean", "--stdin"], cwd=project, input=script, text=True, check=True)
    print(f"PASS source, witness and Spec examples: {name}", flush=True)
    check_mutation(project, module, source, data["mutation_kill"])


if __name__ == "__main__":
    main()
