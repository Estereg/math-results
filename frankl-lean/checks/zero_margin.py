import numpy as np, itertools, sys
from fractions import Fraction
from hw import hw_margin
def canon(f,n,ptab):
    mem=[m for m in range(1<<n) if (f>>m)&1]; return min(sum(1<<t[m] for m in mem) for t in ptab)
def is_block_powerset(F):
    # atoms = minimal nonempty members; F == all unions of atoms and atoms pairwise disjoint
    ne=[a for a in F if a]; at=[a for a in ne if not any(b!=a and (b&a)==b for b in ne)]
    if any(a&b for a,b in itertools.combinations(at,2)): return False
    U={0}
    for a in at: U|={x|a for x in U}
    return U==set(F)
for fn,n,src in [('fam5.bin',5,'all'),('fam6_min3.bin',6,'min3')]:
    fams=np.fromfile(fn,dtype=np.uint64)
    perms=list(itertools.permutations(range(n)))
    ptab=[[sum(1<<p[b] for b in range(n) if (m>>b)&1) for m in range(1<<n)] for p in perms] if n==5 else None
    zs=[]
    for f in fams:
        f=int(f)
        if n==5 and canon(f,n,ptab)!=f: continue
        F=[m for m in range(1<<n) if (f>>m)&1]
        if len(F)<2: continue
        t,_=hw_margin(F,n)
        if abs(t)<1e-7: zs.append(F)
    print(fn,'zero-margin reps:',len(zs),'all block powersets:',all(is_block_powerset(F) for F in zs),'sizes',sorted(len(F) for F in zs))
