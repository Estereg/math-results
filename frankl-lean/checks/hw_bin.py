"""Exact-LP HW check over families stored as uint64 bitsets (n<=6). Usage: hw_bin.py file n part nparts"""
import numpy as np, sys
from hw import hw_margin
fams=np.fromfile(sys.argv[1],dtype=np.uint64); n=int(sys.argv[2]); part,nparts=int(sys.argv[3]),int(sys.argv[4])
bad=0; cnt=0; worst=(9,None); zero=0
for i in range(part,len(fams),nparts):
    f=int(fams[i]); F=[m for m in range(1<<n) if (f>>m)&1]
    if len(F)<2: continue
    t,w=hw_margin(F,n); cnt+=1
    if t is None: print('LP FAILURE',F,flush=True); continue
    if t<worst[0]: worst=(t,F)
    if abs(t)<1e-9: zero+=1
    if t<-1e-9: bad+=1; print('HW FAILS',t,F,flush=True)
print('part',part,'checked',cnt,'violations',bad,'t*=0:',zero,'min t*',worst[0],'at',worst[1],flush=True)
