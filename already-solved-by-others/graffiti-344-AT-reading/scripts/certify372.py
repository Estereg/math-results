#!/usr/bin/env python3
"""Generate certificates for the finite part of the proof of WOWII Conjecture 372 (case p(T)<=2).

For every residue tuple (a,b,c,d) in {0,1,2,3}^4 build T(a,b,c,d):
  vertices u,v adjacent; u carries two pendant paths ("arms") of a and b vertices,
  v carries two arms of c and d vertices.
Find by exhaustive search a maximum open packing S (no two vertices of S have a
common neighbour) and write it out together with the explicit vertex cover C of the
proof.  The independent checker check372.py verifies |S| >= |C| from scratch.
"""
import itertools, json
def build(arms):
    # vertex names: 'u','v', and (i,j) = j-th vertex (1-based from the root) of arm i
    adj={'u':{'v'},'v':{'u'}}
    for i,L in enumerate(arms):
        prev='u' if i<2 else 'v'
        for j in range(1,L+1):
            x=(i,j); adj[x]={prev}; adj[prev].add(x); prev=x
    return adj
def max_open_packing(adj):
    V=list(adj); n=len(V); idx={x:i for i,x in enumerate(V)}
    nb=[sum(1<<idx[w] for w in adj[x]) for x in V]
    for k in range(n,0,-1):
        for S in itertools.combinations(range(n),k):
            used=0; ok=True
            for s in S:
                if used & nb[s]: ok=False; break
                used|=nb[s]
            if ok: return [V[s] for s in S]
def cover(arms):
    C=[]
    odd=[False,False]
    for i,L in enumerate(arms):
        C += [(i,j) for j in range(L-1,0,-2)]      # distances L-1, L-3, ... >= 1 from the root
        if L%2==1: odd[i//2]=True
    if odd[0]: C.append('u')
    if odd[1]: C.append('v')
    if not (odd[0] or odd[1]): C.append('u')
    return C
out=[]
for arms in itertools.product(range(4),repeat=4):
    adj=build(arms)
    S=max_open_packing(adj); C=cover(arms)
    out.append({"arms":list(arms),"packing":[x if isinstance(x,str) else list(x) for x in S],
                "cover":[x if isinstance(x,str) else list(x) for x in C]})
    assert len(S)>=len(C), arms
json.dump(out,open("certificates372.json","w"),indent=0)
print("wrote",len(out),"certificates; min slack",min(len(o["packing"])-len(o["cover"]) for o in out))
