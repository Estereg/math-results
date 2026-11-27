#!/usr/bin/env python3
"""Numerical cross-check (not the proof) of WOWII Conjectures 343 and 344 and of the
ingredients of the proof, on ALL trees with 3 <= n <= N vertices.

  DHH   : gamma_t(T) <= A(T) + 1                     (Desormeaux-Haynes-Henning 2013, cited)
  C344  : gamma_t(T) <= A(T) - 1 + c(T[N(L) u L])
  C343  : if T has a vertex of degree 2: gamma_t(T) <= A(T) + ceil(c(T[D2])/2)
  LEMMA : if T[S u L] is connected then V = S u L and gamma_t(T) <= max(2,|S|) <= A(T)

gamma_t is computed twice: by a 4-state tree DP and (n <= BR) by brute force over subsets.
"""
import sys, itertools, networkx as nx
INF=10**9
def gamma_t_dp(n,adj):
    par=[-1]*n; order=[]; st=[0]; seen=[False]*n; seen[0]=True
    while st:
        v=st.pop(); order.append(v)
        for w in adj[v]:
            if not seen[w]: seen[w]=True; par[w]=v; st.append(w)
    # in1: v in D, has a child in D      in0: v in D, no child in D (parent must be in D)
    # out1: v not in D, has a child in D  out0: v not in D, no child in D (parent must be in D)
    in1=[INF]*n; in0=[INF]*n; out1=[INF]*n; out0=[INF]*n
    for v in reversed(order):
        ch=[w for w in adj[v] if w!=par[v]]
        # v in D: children may be in1,in0 (in D) or out1,out0 (out0 is dominated by v)
        tot=0; delta=INF; allout=0
        for w in ch:
            best=min(in1[w],in0[w],out1[w],out0[w]); tot+=best
            delta=min(delta,min(in1[w],in0[w])-best)
            allout+=min(out1[w],out0[w])
        in0[v]=1+allout
        in1[v]=1+tot+delta if ch else INF
        # v not in D: children cannot rely on v: allowed in1, out1
        tot=0; delta=INF; allout=0
        for w in ch:
            best=min(in1[w],out1[w]); tot+=best; delta=min(delta,in1[w]-best); allout+=out1[w]
        out0[v]=min(allout,INF)
        out1[v]=min(tot+delta,INF) if ch else INF
    return min(in1[0],out1[0])
def gamma_t_brute(n,adj):
    nb=[sum(1<<w for w in adj[v]) for v in range(n)]
    for k in range(2,n+1):
        for S in itertools.combinations(range(n),k):
            m=0
            for v in S: m|=1<<v
            if all(nb[v]&m for v in range(n)): return k
def ncomp(X,adj):
    X=set(X); seen=set(); c=0
    for s in X:
        if s in seen: continue
        c+=1; st=[s]; seen.add(s)
        while st:
            v=st.pop()
            for w in adj[v]:
                if w in X and w not in seen: seen.add(w); st.append(w)
    return c
N=int(sys.argv[1]) if len(sys.argv)>1 else 16; BR=12
tot=0; tight344=0; conn=0
for n in range(3,N+1):
    c=0
    for T in nx.nonisomorphic_trees(n):
        adj=[list(T[v]) for v in range(n)]; deg=[len(a) for a in adj]
        g=gamma_t_dp(n,adj)
        if n<=BR: assert g==gamma_t_brute(n,adj)
        A=0; s=0
        for x in sorted(deg):
            if s+x<=n-1: s+=x; A+=1
            else: break
        L=[v for v in range(n) if deg[v]==1]; S={adj[v][0] for v in L}
        k=ncomp(S|set(L),adj)
        assert g<=A+1, "DHH"
        assert g<=A-1+k, "C344"
        if g==A-1+k: tight344+=1
        D2=[v for v in range(n) if deg[v]==2]
        if D2: assert g<=A+(ncomp(D2,adj)+1)//2, "C343"
        if k==1:
            conn+=1
            assert len(S)+len(L)==n and g<=max(2,len(S))<=A, "LEMMA"
        c+=1
    tot+=c; print("n =",n,"trees",c,flush=True)
print("all",tot,"trees OK; T[S u L] connected in",conn,"; equality in 344 for",tight344)
