#!/usr/bin/env python3
"""Independent sanity check of the full statement of WOWII Conjecture 372 on ALL trees
with 3 <= n <= N vertices (networkx tree generator; invariants by brute force / DP,
sharing no code with certify372.py or check372.py).

Checks for every tree T:
  * if p(T) >= 2:  gamma_t(T) * (p(T)-1) >= vc(T)        (the conjecture)
  * if p(T) <= 2:  gamma_t(T) >= vc(T)                   (Theorem 2 of the report)
  * always:        3*gamma_t(T) >= 2*(vc(T)+1)           (Lemma 1 of the report)
"""
import sys, itertools, networkx as nx
def gamma_t(n,nb):
    full=range(n)
    for k in range(2,n+1):
        for S in itertools.combinations(full,k):
            m=0
            for v in S: m|=1<<v
            if all(nb[v]&m for v in full): return k
def vc(n,edges):
    for k in range(0,n+1):
        for S in itertools.combinations(range(n),k):
            m=0
            for v in S: m|=1<<v
            if all((m>>x)&1 or (m>>y)&1 for x,y in edges): return k
def pathcover(n,adj):
    # p(T) = n - (max number of edges of a spanning linear forest); DP on the rooted tree.
    # f[v][j] = max edges in subtree of v, with v having j (0 or 1) child edges used... j in {0,1,2}
    sys.setrecursionlimit(10000)
    def dfs(v,par):
        best=[0,-10**9,-10**9]   # best[j]: v uses exactly j edges to children
        for w in adj[v]:
            if w==par: continue
            cw=dfs(w,v)
            free=max(cw)                 # edge vw not used
            link=max(cw[0],cw[1])+1      # edge vw used: w must have <=1 child edges
            nb=[-10**9]*3
            for j in range(3):
                if best[j]<0 and j>0 and best[j]<-10**8: 
                    pass
                nb[j]=max(nb[j],best[j]+free)
                if j<2: nb[j+1]=max(nb[j+1],best[j]+link)
            best=nb
        return best
    return n-max(dfs(0,-1))
def pathcover_brute(n,edges):
    best=0
    for k in range(len(edges),0,-1):
        for E in itertools.combinations(edges,k):
            deg=[0]*n
            for x,y in E: deg[x]+=1; deg[y]+=1
            if max(deg)<=2: return n-k
    return n
N=int(sys.argv[1]) if len(sys.argv)>1 else 14
tot=0; p2=0; tight=0
for n in range(3,N+1):
    c=0
    for T in nx.nonisomorphic_trees(n):
        edges=list(T.edges()); adj=[list(T[v]) for v in range(n)]
        nb=[sum(1<<w for w in adj[v]) for v in range(n)]
        g=gamma_t(n,nb); c_=vc(n,edges); p=pathcover(n,adj)
        if n<=9: assert p==pathcover_brute(n,edges)
        if p>=2: assert g*(p-1)>=c_, ("CONJ372 FAILS",edges)
        if p<=2:
            assert g>=c_, ("THM2 FAILS",edges); p2+=1
            if g==c_: tight+=1
        assert 3*g>=2*(c_+1), ("LEMMA1 FAILS",edges)
        c+=1
    tot+=c; print("n =",n,"trees",c,flush=True)
print("all",tot,"trees OK; trees with p<=2:",p2,"of which gamma_t = vc:",tight)
