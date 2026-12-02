"""Compare the support bound 2gt <= n+s2 with DLPW10 Thm 1 (2gt <= n+|S*|-(l-s), non-star) and Thm 4 (2gt<=n+|S*|),
on all trees up to n=9 (Pruefer, dedup by AHU). Also test candidate common strengthening 2gt <= n + |S* cap D2|."""
import itertools
def from_pruefer(seq,n):
    deg=[1]*n
    for x in seq: deg[x]+=1
    adj=[set() for _ in range(n)]
    for x in seq:
        leaf=min(i for i in range(n) if deg[i]==1)
        adj[leaf].add(x); adj[x].add(leaf); deg[leaf]-=1; deg[x]-=1
    u,v=[i for i in range(n) if deg[i]==1]; adj[u].add(v); adj[v].add(u); return adj
def canon(adj):
    n=len(adj); d=[len(a) for a in adj]; rem=set(range(n)); layer=[v for v in range(n) if d[v]<=1]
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
    return min(enc(c,-1) for c in rem)
def gt(adj):
    n=len(adj)
    for k in range(1,n+1):
        for D in itertools.combinations(range(n),k):
            S=set(D)
            if all(adj[v]&S for v in range(n)): return k
stats={'s2_better_than_thm1':0,'thm1_better_than_s2':0,'cand_fail':0,'trees':0}
ex={}
for n in range(3,10):
    seen=set()
    for seq in itertools.product(range(n),repeat=n-2):
        adj=from_pruefer(seq,n); c=canon(adj)
        if c in seen: continue
        seen.add(c); stats['trees']+=1
        deg=[len(a) for a in adj]; L={v for v in range(n) if deg[v]==1}
        S={v for v in range(n) if adj[v]&L}; Sst={v for v in S if not adj[v]&S}
        s2=sum(deg[v]==2 for v in S); g=gt(adj)
        star = len(L)==n-1
        if not star:
            t1=n+len(Sst)-(len(L)-len(S))
            if n+s2<t1: stats['s2_better_than_thm1']+=1; ex.setdefault('s2<thm1',(n,[sorted(a) for a in adj]))
            if t1<n+s2: stats['thm1_better_than_s2']+=1; ex.setdefault('thm1<s2',(n,[sorted(a) for a in adj]))
        cand=len([v for v in Sst if deg[v]==2])
        if 2*g>n+cand:
            stats['cand_fail']+=1; ex.setdefault('cand_fail',(n,g,[sorted(a) for a in adj]))
print(stats); 
for k,v in ex.items(): print(k,v)
