import sys
sys.path.insert(0,'../referee')
from trees_ref import gen, from_canon, gamma_t, annihilation
N=int(sys.argv[1])
for n,level in gen(N):
    if n<3: continue
    ext=[];minslack=99;ms=None;cnt=0
    for s in level:
        adj=from_canon(s); g=gamma_t(adj); A=annihilation(adj)
        deg=[len(a) for a in adj]
        S={v for v in range(n) if any(deg[w]==1 for w in adj[v])}
        iso=sum(1 for v in S if not any(w in S for w in adj[v]))
        if g==A+1: ext.append((s,iso,len(S)))
        if iso==0:
            cnt+=1
            if A-g<minslack: minslack=A-g;ms=s
    print(n,len(level),'noiso',cnt,'minslack',minslack,ms,'ext',len(ext),flush=True)
    for e in ext: print('   EXT',e)
