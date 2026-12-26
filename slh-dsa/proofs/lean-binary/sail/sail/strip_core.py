#!/usr/bin/env python3
"""Drop corelib function bodies that sail's :ast dump re-emits (they clash with the auto-loaded corelib)."""
import sys,re
src,dst=sys.argv[1],sys.argv[2]
lines=open(src).read().split('\n')
out=[];i=0;dropped=[]
CORE_FUNS={'__id'}
while i<len(lines):
    m=re.match(r'function (\w+)\b',lines[i])
    if m and m.group(1) in CORE_FUNS:
        if out and out[-1].startswith('$[complete]'): out.pop()
        dropped.append(m.group(1)); i+=1; continue
    out.append(lines[i]); i+=1
open(dst,'w').write('\n'.join(out))
print('strip_core: dropped',dropped,file=sys.stderr)
