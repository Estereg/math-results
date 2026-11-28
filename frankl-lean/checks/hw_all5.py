"""Exhaustive HW check over all n=5 union-closed families (with empty set), one representative per orbit of S_5.
Usage: hw_all5.py part nparts"""
import numpy as np, sys, itertools
from hw import hw_margin
part,nparts=int(sys.argv[1]),int(sys.argv[2])
fams=np.fromfile('fam5.bin',dtype=np.uint64)
perms=list(itertools.permutations(range(5)))
ptab=[[sum(1<<p[b] for b in range(5) if (m>>b)&1) for m in range(32)] for p in perms]
def canon(f):
    mem=[m for m in range(32) if (f>>m)&1]; best=None
    for t in ptab:
        g=0
        for m in mem: g|=1<<t[m]
        if best is None or g<best: best=g
    return best
worst=(9,None); bad=0; done=0
for i in range(part,len(fams),nparts):
    f=int(fams[i])
    if canon(f)!=f: continue
    F=[m for m in range(32) if (f>>m)&1]
    if len(F)<2: continue
    t,w=hw_margin(F,5); done+=1
    if t<worst[0]: worst=(t,F)
    if t<-1e-9: bad+=1; print('HW FAILS',t,F,flush=True)
print('part',part,'orbit reps checked',done,'violations',bad,'min t*',worst,flush=True)
