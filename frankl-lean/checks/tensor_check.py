"""Sanity checks for the tensor-power argument (Frankl => MWF).
(1) Brute force: for a small F and monotone integer g on F^{⊗k}, build the cube extension K~ explicitly, verify it is union-closed,
    verify the frequency formulas (U-elements: sum_{A∋u} 2^g(A); cube element p_i: half the mass of {g >= i}).
(2) Convergence: marginal w_k(A) = sum_{A_2..A_k} 2^{floor(theta(A)+sum theta(A_i))} divided by w(A) tends to a constant in A.
"""
import itertools, math, random
from fractions import Fraction
def closure(gens):
    F={0}
    for g in gens: F|={a|g for a in F}
    return sorted(F)
def check_extension(F,n,k,theta):
    # members of F^{⊗k} as tuples; ground = k copies of [n]; cube elements indexed 1..G
    tuples=list(itertools.product(F,repeat=k))
    g={t: math.floor(sum(theta[a] for a in t)+1e-12) for t in tuples}
    mn=min(g.values()); g={t:v-mn for t,v in g.items()}; G=max(g.values())
    def enc(t,S): # frozenset encoding
        return (t,S)
    K=set()
    for t in tuples:
        for S in range(1<<g[t]): K.add((t,S))   # S subset of {p_1..p_{g(t)}} as bitmask
    # union-closure
    for (t,S) in K:
        for (u,T) in K:
            v=tuple(a|b for a,b in zip(t,u))
            assert (v,S|T) in K, 'NOT union-closed'
    tot=len(K); assert tot==sum(2**g[t] for t in tuples)
    # frequency of element x in copy 1
    for x in range(n):
        fx=sum(1 for (t,S) in K if (t[0]>>x)&1)
        assert fx==sum(2**g[t] for t in tuples if (t[0]>>x)&1)
    for i in range(G):
        fp=sum(1 for (t,S) in K if (S>>i)&1)
        assert 2*fp==sum(2**g[t] for t in tuples if g[t]>=i+1) and 2*fp<tot
    return tot
F=closure([0b011,0b101,0b110]); n=3   # {∅,12,13,23,123}
random.seed(1)
w={a: 1.0 for a in F}; w[0b111]=2.7; w[0b011]=1.5; w[0b101]=1.5; w[0b110]=1.9   # monotone
assert all(w[a]<=w[b] for a in F for b in F if (a&b)==a)
theta={a: math.log2(w[a]) for a in F}
for k in (1,2,3): print('k=%d: cube extension is union-closed, formulas hold, |K~|=%d'%(k,check_extension(F,n,k,theta)))
# (2) convergence of the marginal ratio
def marginal(k):
    # distribution of sum of theta over k-1 coordinates with multiplicity (exact enumeration via dict of sums)
    dist={0.0:1.0}
    for _ in range(k-1):
        nd={}
        for s,c in dist.items():
            for a in F: nd[round(s+theta[a],9)]=nd.get(round(s+theta[a],9),0)+c
        dist=nd
    return {a: sum(c*2**math.floor(theta[a]+s+1e-12) for s,c in dist.items()) for a in F}
for k in (1,2,4,8,16,30):
    m=marginal(k); r=[m[a]/w[a] for a in F]; print('k=%2d  max/min of marginal_k(A)/w(A) over A = %.6f'%(k,max(r)/min(r)))
