#!/usr/bin/env python3
"""Exploration (not part of the proof): brute-force gamma_t versus matching number
for all trees T(a,b,c,d) (two paths joined by an edge) with at most N vertices."""
import itertools, sys, collections
def build(a,b,c,d):
    adj={0:[1],1:[0]}; nxt=2
    for root,L in ((0,a),(0,b),(1,c),(1,d)):
        prev=root
        for _ in range(L):
            adj[nxt]=[prev]; adj[prev].append(nxt); prev=nxt; nxt+=1
    return adj
def gt(adj):
    n=len(adj); nb=[sum(1<<w for w in adj[v]) for v in range(n)]
    for k in range(1,n+1):
        for S in itertools.combinations(range(n),k):
            m=sum(1<<v for v in S)
            if all(nb[v]&m for v in range(n)): return k
def mu(adj):
    deg={v:len(adj[v]) for v in adj}; alive=set(adj); cnt=0
    q=collections.deque(v for v in adj if deg[v]==1)
    while q:
        v=q.popleft()
        if v not in alive or deg[v]!=1: continue
        u=[w for w in adj[v] if w in alive][0]
        cnt+=1
        alive.discard(v); alive.discard(u)
        for w in adj[u]:
            if w in alive:
                deg[w]-=1
                if deg[w]==1: q.append(w)
    return cnt
N=int(sys.argv[1]) if len(sys.argv)>1 else 14
bad=0; tot=0
for a in range(0,N+1):
  for b in range(a,N+1):
    for c in range(a,N+1):
      for d in range(c,N+1):
        if a+b+c+d+2>N or a+b+c+d+2<3: continue
        adj=build(a,b,c,d); tot+=1
        g=gt(adj); m=mu(adj)
        if g<m: bad+=1; print("VIOLATION",a,b,c,d,"gt",g,"mu",m)
print("trees checked",tot,"violations",bad)
