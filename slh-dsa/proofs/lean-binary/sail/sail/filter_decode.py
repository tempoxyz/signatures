#!/usr/bin/env python3
"""Rewrite sail-arm src/instrs64.sail for the bridge slice.

Every `function clause __DecodeA64_<group>` keeps its pattern and guard
verbatim.  Its body is kept verbatim when it calls one of the KEEP decode
functions; otherwise the body is replaced by `throw(Error_Undefined())`.
Clause order, patterns and guards (which alone decide which clause a word
selects) are unchanged, so for a word whose selected clause is a KEEP clause
the sliced decoder behaves exactly like the original.
"""
import re, sys
KEEP = set(l.strip() for l in open(sys.argv[3]) if l.strip() and not l.startswith('#'))
src = open(sys.argv[1]).read()
out = []
i = 0
pat = re.compile(r'^function clause (__DecodeA64_\w+) \(', re.M)
kept = replaced = 0
seen = set()
pos = 0
for m in pat.finditer(src):
    if m.start() < pos: continue
    # clause header ends at ') = {\n'
    hdr_end = src.index(') = {\n', m.start()) + len(') = {\n')
    # body ends at first line that is exactly '}\n' after header
    body_end = src.index('\n}\n', hdr_end) + 1
    body = src[hdr_end:body_end]
    calls = re.findall(r'^    (decode_\w+)\(', body, re.M)
    out.append(src[pos:hdr_end])
    if calls and calls[-1] in KEEP:
        out.append(body); kept += 1; seen.add(calls[-1])
    else:
        out.append('    throw(Error_Undefined())\n'); replaced += 1
    pos = body_end
out.append(src[pos:])
open(sys.argv[2], 'w').write(''.join(out))
missing = KEEP - seen
print(f'kept {kept} clauses, replaced {replaced}; missing keep: {sorted(missing)}', file=sys.stderr)
sys.exit(1 if missing else 0)
