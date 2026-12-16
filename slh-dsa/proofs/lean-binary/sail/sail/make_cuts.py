#!/usr/bin/env python3
"""Emit a Sail splice file that replaces every function named in a cut list
by a body that only throws Error_ImplementationDefined("bridge-cut <name>").
A cut therefore never silently changes a result: reaching it makes the step
throw, so any theorem/test that shows bridge_step returns normally also shows
no cut function was reached."""
import re, sys
srcs, cutfile, out = sys.argv[1:-2], sys.argv[-2], sys.argv[-1]
cuts = [l.split('#')[0].strip() for l in open(cutfile)]
cuts = [c for c in cuts if c]
text = ''.join(open(s).read() for s in srcs)
res = []
for c in cuts:
    m = re.search(r'^function ' + re.escape(c) + r'\b(.*?) = ', text, re.M)
    if not m:
        sys.exit(f'no definition for cut {c}')
    res.append(f'function {c}{m.group(1)} = throw(Error_ImplementationDefined("bridge-cut {c}"))\n')
open(out, 'w').write(''.join(res))
