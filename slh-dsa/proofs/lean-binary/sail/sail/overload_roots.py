#!/usr/bin/env python3
"""Print every function named in an 'overload' of the sail library files and prelude.sail, so the slicer keeps
overload members that the type checker resolves implicitly (vector_update, vector_access, ...)."""
import sys,re
names=[]
for f in sys.argv[1:]:
    t=open(f).read()
    for m in re.finditer(r'^overload\s+[^=]+=\s*\{([^}]*)\}',t,re.M):
        for n in m.group(1).split(','):
            n=n.strip()
            if n and n not in names: names.append(n)
print(' '.join(names))
