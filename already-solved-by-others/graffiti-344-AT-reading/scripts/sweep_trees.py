#!/usr/bin/env python3
"""Sweep of open WOWII tree conjectures on all trees with 3<=n<=N (exploration)."""
import sys, itertools, math, collections, networkx as nx
from fractions import Fraction as F
def gamma_t(n,adj):
    INF=10**9
    order=[];par=[-1]*n;st=[0];seen=[False]*n;seen[0]=True
    while st:
        v=st.pop();order.append(v)
        for w in adj[v]:
            if not seen[w]: seen[w]=True;par[w]=v;st.append(w)
    a=[0]*n;b=[0]*n;c=[0]*n;d=[0]*n
    for v in reversed(order):
        ch=[w for w in adj[v] if w!=par[v]]
        # v in D
        s=0;best=INF
        for w in ch:
            m=min(a[w],b[w],c[w],d[w]); s+=m; best=min(best,min(a[w],b[w])-m)
        b[v]=1+s; a[v]=1+s+best if ch else INF
        # v not in D
        s=0;best=INF
        for w in ch:
            m=min(a[w],c[w]); s+=m; best=min(best,a[w]-m)
        d[v]=s if s<INF else INF; c[v]=s+best if ch else INF
        # d requires children in c (not in D)?  no: children may be in D (state a) -> then v is dominated; d = "not yet dominated" is an upper relaxation: allow.
        d[v]=sum(c[w] for w in ch)
    return min(a[0],c[0])
def gt_brute(n,adj):
    nb=[sum(1<<w for w in adj[v]) for v in range(n)]
    for k in range(2,n+1):
        for S in itertools.combinations(range(n),k):
            m=sum(1<<v for v in S)
            if all(nb[v]&m for v in range(n)): return k
def comps(S,adj):
    S=set(S);seen=set();sizes=[]
    for s in S:
        if s in seen: continue
        st=[s];seen.add(s);k=0
        while st:
            v=st.pop();k+=1
            for w in adj[v]:
                if w in S and w not in seen: seen.add(w);st.append(w)
        sizes.append(k)
    return sizes
def isolates(S,adj):
    S=set(S); return sum(1 for s in S if not any(w in S for w in adj[s]))
def ceil(x): return math.ceil(x)
N=int(sys.argv[1]) if len(sys.argv)>1 else 14
first={}
def rec(name,ok,n,edges,info):
    if not ok and name not in first:
        first[name]=(n,edges,info); print("COUNTEREXAMPLE",name,"n=",n,edges,info,flush=True)
for n in range(3,N+1):
    for T in nx.nonisomorphic_trees(n):
        adj=[list(T[v]) for v in range(n)]; edges=list(T.edges())
        g=gamma_t(n,adj)
        if n<=11: assert g==gt_brute(n,adj),(edges,g)
        deg=[len(x) for x in adj]; ds=sorted(deg); m=n-1
        dist=[None]*n
        for s in range(n):
            dd=[-1]*n;dd[s]=0;q=collections.deque([s])
            while q:
                v=q.popleft()
                for w in adj[v]:
                    if dd[w]<0: dd[w]=dd[v]+1;q.append(w)
            dist[s]=dd
        ecc=[max(r) for r in dist]; rad=min(ecc); diam=max(ecc)
        C=[v for v in range(n) if ecc[v]==rad]; B=[v for v in range(n) if ecc[v]==diam]
        L=[v for v in range(n) if deg[v]==1]; S=sorted({adj[v][0] for v in L})
        D2=[v for v in range(n) if deg[v]==2]; Dmax=max(deg); M=[v for v in range(n) if deg[v]==Dmax]
        A=0;s=0
        for x in ds:
            if s+x<=m: s+=x;A+=1
            else: break
        def dset(X,v): return min(dist[x][v] for x in X)
        def eccset(X): return max([dset(X,v) for v in range(n) if v not in X] or [0])
        def distavg_set(X):
            vals=[dset(X,v) for v in range(n) if dset(X,v)>0]
            return F(sum(vals),len(vals)) if vals else None
        def distavg_between(X):
            vals=[dist[x][y] for x in X for y in X if x!=y]
            return F(sum(vals),len(vals)) if vals else None
        cnt=collections.Counter(deg); mx=max(cnt.values()); modes=[k for k in cnt if cnt[k]==mx]
        lowmed=ds[(n-1)//2]; upmed=ds[n//2]; med=F(lowmed+upmed,2)
        # Havel-Hakimi: steps until a zero appears
        seq=sorted(deg,reverse=True);k=0
        while 0 not in seq:
            d1=seq[0];seq=seq[1:]
            for i in range(d1): seq[i]-=1
            seq.sort(reverse=True);k+=1
        cSL=len(comps(S+L,adj))
        info=dict(gt=g,A=A)
        rec("342",g<=A+ceil(F(isolates(S,adj),2)),n,edges,info)
        if D2: rec("343",g<=A+ceil(F(len(comps(D2,adj)),2)),n,edges,info)
        rec("344",g<=A-1+cSL,n,edges,info)
        x=distavg_set(L)
        if x is not None: rec("356",g>=len(C)*x,n,edges,info)
        rec("358",g>=F(eccset(C),2)+isolates(S,adj),n,edges,info)
        rec("359",g>=F(eccset(C),2)+cSL,n,edges,info)
        rec("369",g>=len(modes)+(n%2)*k,n,edges,info)
        x=distavg_between(B)
        if x is not None: rec("374",g>=x+med,n,edges,info)
        rec("375",g>=eccset(B)+lowmed,n,edges,info)
        rec("377",g>=isolates(M,adj)+upmed,n,edges,info)
        e=eccset(C)
        if e>1: rec("380",g*(e-1)>=sum(1 for v in range(n) if deg[v]%2==0),n,edges,info)
        ND2=set(D2)|{w for v in D2 for w in adj[v]}
        x=distavg_between(C)
        rec("241",g>=math.floor(len(comps(ND2,adj))+(x if x is not None else 0)),n,edges,info)
        rec("242",g>=F(len(comps(ND2,adj))+F(sum(ecc),n),2),n,edges,info)
    print("done n=",n,flush=True)
print("surviving:",[c for c in "342 343 344 356 358 359 369 374 375 377 380 241 242".split() if c not in first])
