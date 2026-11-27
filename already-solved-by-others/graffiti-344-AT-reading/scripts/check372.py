#!/usr/bin/env python3
"""Independent checker for certificates372.json (finite part of the proof, case p(T)<=2).

Written separately from certify372.py: trees are rebuilt as edge lists on integer
vertices, and every property is tested straight from its definition.

For each (a,b,c,d) in {0,1,2,3}^4 it checks
  (1) the certificate's packing S is an open packing of T(a,b,c,d):
      no vertex of the tree has two neighbours in S;
  (2) the certificate's cover C meets every edge;
  (3) |S| >= |C|;
  (4) |C| equals the closed formula B(a,b,c,d) used in the proof.
It also re-checks, for all arm lengths up to LMAX, the two reduction facts of the
proof by explicit construction (extension of packing and of cover by 4 arm vertices).
"""
import json, itertools, sys
def tree(arms):
    name={'u':0,'v':1}; edges=[(0,1)]; n=2
    for i,L in enumerate(arms):
        prev=0 if i<2 else 1
        for j in range(1,L+1):
            name[(i,j)]=n; edges.append((prev,n)); prev=n; n+=1
    return n,edges,name
def is_open_packing(n,edges,S):
    S=set(S); cnt=[0]*n
    for x,y in edges:
        if y in S: cnt[x]+=1
        if x in S: cnt[y]+=1
    return max(cnt)<=1
def is_cover(edges,C):
    C=set(C); return all(x in C or y in C for x,y in edges)
def B(arms):
    ou = arms[0]%2==1 or arms[1]%2==1
    ov = arms[2]%2==1 or arms[3]%2==1
    return sum(L//2 for L in arms)+max(1,int(ou)+int(ov))
key=lambda x: x if isinstance(x,str) else tuple(x)
certs={tuple(c["arms"]):c for c in json.load(open("certificates372.json"))}
assert len(certs)==256
for arms in itertools.product(range(4),repeat=4):
    c=certs[arms]; n,edges,name=tree(arms)
    S=[name[key(x)] for x in c["packing"]]; C=[name[key(x)] for x in c["cover"]]
    assert len(set(S))==len(S) and len(set(C))==len(C)
    assert is_open_packing(n,edges,S), ("packing",arms)
    assert is_cover(edges,C), ("cover",arms)
    assert len(S)>=len(C), ("size",arms)
    assert len(C)==B(arms), ("formula",arms)
print("256 residue certificates verified: open packing, vertex cover, |S|>=|C|=B")

# Reduction facts, checked by explicit construction for all arms <= LMAX.
LMAX=int(sys.argv[1]) if len(sys.argv)>1 else 11
cnt=0
for arms in itertools.product(range(LMAX+1),repeat=4):
    r=tuple(L%4 for L in arms); q=[L//4 for L in arms]
    c=certs[r]; n,edges,name=tree(arms)
    S=[name[key(x)] for x in c["packing"]]
    C=set()
    for i,L in enumerate(arms):
        for t in range(q[i]):                      # block t uses arm positions r+4t+1 .. r+4t+4
            base=r[i]+4*t
            S += [name[(i,base+3)],name[(i,base+4)]]
        C |= {name[(i,j)] for j in range(L-1,0,-2)}
    ou = arms[0]%2==1 or arms[1]%2==1; ov = arms[2]%2==1 or arms[3]%2==1
    if ou: C.add(0)
    if ov: C.add(1)
    if not(ou or ov): C.add(0)
    assert is_open_packing(n,edges,S) and is_cover(edges,C)
    assert len(S)==len(c["packing"])+2*sum(q) and len(C)==B(arms)==B(r)+2*sum(q)
    assert len(S)>=len(C)
    cnt+=1
print("extension construction verified for all",cnt,"arm tuples with arms <=",LMAX)
