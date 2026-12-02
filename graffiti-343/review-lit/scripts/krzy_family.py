"""Generate Krzywkowski (BIMS 41 (2015) 1339-1344) family T by operations O1-O3 (literal reading)
and test gamma_t == (n+s)/2 and s == s2 (every support vertex has degree 2)."""
import itertools
def gt(adj):
    n=len(adj); best=None
    for k in range(1,n+1):
        for D in itertools.combinations(range(n),k):
            S=set(D)
            if all(any(w in S for w in adj[v]) for v in range(n)): return k
def canon(adj):
        return None
def ops(adj):
    n=len(adj); deg=[len(a) for a in adj]
    leaves={v for v in range(n) if deg[v]==1}
    sup={v for v in range(n) if any(w in leaves for w in adj[v])}
    weak={v for v in sup if sum(w in leaves for w in adj[v])==1}
    def attach(base, path):  # path vertices appended; returns new adj
        new=[set(a) for a in adj]; idx=list(range(n,n+len(path)))
        for i in range(len(idx)): new.append(set())
        for a,b in zip(idx,idx[1:]): new[a].add(b); new[b].add(a)
        return new, idx
    res=[]
    # P3 subpaths x-y-z hanging? "a vertex adjacent to a path P3": read as vertex x having a neighbour y with y-z-w? use: x adjacent to an end of an induced pendant P3? take literal broad reading: x adjacent to some vertex y such that y lies on a P3 not containing x -> almost all; use pendant P3 reading: x adj to y, deg y=2, y adj z, deg z=2, z adj leaf.
    for x in range(n):
        # O1 (pendant-P3 reading)
        ok=False
        for y in adj[x]:
            if deg[y]==2:
                z=next(iter(adj[y]-{x}))
                if deg[z]==2:
                    w=next(iter(adj[z]-{y}))
                    if deg[w]==1: ok=True
        # O2
        ok2 = x not in leaves and any(y in sup for y in adj[x])
        for flag in (ok,ok2):
            if flag:
                new,(u,v,l)=attach(x,[0,1,2]); new[x].add(u); new[u].add(x); res.append(new)
    for x in leaves:
        y=next(iter(adj[x]))
        if y in weak:
            new,(t,u,v,w)=attach(x,[0,1,2,3]); new[x].add(t); new[t].add(x); res.append(new)
    return res
def key(adj):
    n=len(adj); deg=[len(a) for a in adj]; rem=set(range(n)); layer=[v for v in range(n) if deg[v]<=1]; d=deg[:]
    while len(rem)>2:
        nl=[]
        for v in layer:
            rem.discard(v)
            for w in adj[v]:
                if w in rem:
                    d[w]-=1
                    if d[w]==1: nl.append(w)
        layer=nl
    def enc(v,p): return '('+''.join(sorted(enc(w,v) for w in adj[v] if w!=p))+')'
    return min(enc(c,-1) for c in rem), None
P2=[{1},{0}]; P3=[{1},{0,2},{1}]
seen={}; frontier=[P2,P3]; bad=0; cnt=0
while frontier:
    nxt=[]
    for adj in frontier:
        h,_=key(adj)
        if h in seen: continue
        seen[h]=1; cnt+=1
        n=len(adj); deg=[len(a) for a in adj]; leaves={v for v in range(n) if deg[v]==1}
        sup={v for v in range(n) if any(w in leaves for w in adj[v])}; s=len(sup); s2=sum(deg[v]==2 for v in sup)
        g=gt(adj)
        if 2*g!=n+s or (n>=3 and s!=s2):
            bad+=1; print('VIOLATION n',n,'s',s,'s2',s2,'gt',g,'adj',adj)
        if n<=13: nxt+=ops(adj)
    frontier=nxt
print('family members generated (n<=16):',cnt,'violations:',bad)
