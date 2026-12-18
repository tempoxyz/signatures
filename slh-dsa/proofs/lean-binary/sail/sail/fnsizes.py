import re,sys
src=open(sys.argv[1]).read().split('\n')
sizes={};cur=None;start=0
for i,l in enumerate(src):
    m=re.match(r'^function (clause )?(\w+)',l)
    if m:
        if cur: sizes[cur]=sizes.get(cur,0)+i-start
        cur=m.group(2);start=i
    elif l.startswith(('val ','register ','type ','struct ','enum ','union ','bitfield ','overload ','let ')):
        if cur: sizes[cur]=sizes.get(cur,0)+i-start
        cur=None
print(len(sizes), sum(sizes.values()))
for k,v in sorted(sizes.items(),key=lambda x:-x[1])[:int(sys.argv[2])]: print(v,k)
