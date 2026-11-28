"""Structure of the worst monotone weight.
For a union-closed family F:  v(F) = min over monotone ω ≥ 0 (sum 1) of max_x ω(F_x)   (LP; weighted FUNC says v ≥ 1/2)
                              p(F) = min over nonempty up-sets V of max_x |V_x|/|V|       (pure strategies; FUNC for up-sets)
Always v ≤ p.  Report how often v < p, the largest gap, the number of distinct values (levels) of an optimal ω,
and whether an optimal ω can be chosen two-valued.  Usage: worst_weight.py part nparts   (all n=5 orbit reps)"""
import numpy as np, sys, itertools
from scipy.optimize import linprog
from hw import covers
def v_lp(F,n):
    m=len(F); idx={a:i for i,a in enumerate(F)}; cov=covers(F)
    # variables ω_A (m), z ; minimize z ; ω(F_x) ≤ z ; ω_A ≤ ω_B for covers ; sum ω = 1
    c=np.zeros(m+1); c[-1]=1; rows=[]; b=[]
    for x in range(n):
        r=np.zeros(m+1)
        for a,i in idx.items():
            if (a>>x)&1: r[i]=1
        r[-1]=-1; rows.append(r); b.append(0)
    for (a,bb) in cov:
        r=np.zeros(m+1); r[idx[a]]=1; r[idx[bb]]=-1; rows.append(r); b.append(0)
    Aeq=np.zeros((1,m+1)); Aeq[0,:m]=1
    res=linprog(c,A_ub=np.array(rows),b_ub=b,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*m+[(None,None)],method='highs')
    return res.fun, res.x[:m]
def upsets(F):
    # enumerate nonempty up-sets via antichains of minimal elements (families are small)
    F=sorted(F); out=set()
    up={a: frozenset(b for b in F if (a&b)==a) for a in F}
    def rec(i,cur):
        if i==len(F):
            if cur: out.add(cur)
            return
        rec(i+1,cur); rec(i+1,cur|up[F[i]])
    rec(0,frozenset()); return out
def p_pure(F,n):
    best=2
    for V in upsets(F):
        mx=max(sum(1 for a in V if (a>>x)&1) for x in range(n))/len(V)
        best=min(best,mx)
    return best
part,nparts=int(sys.argv[1]),int(sys.argv[2]); fams=np.fromfile('fam5.bin',dtype=np.uint64)
perms=list(itertools.permutations(range(5))); ptab=[[sum(1<<p[b] for b in range(5) if (m>>b)&1) for m in range(32)] for p in perms]
cnt=0; gaps=0; maxgap=(0,None); minv=(9,None)
for i in range(part,len(fams),nparts):
    f=int(fams[i]); F=[m for m in range(32) if (f>>m)&1]
    if len(F)<2 or len(F)>14 or min(sum(1<<t[m] for m in F) for t in ptab)!=f: continue
    v,w=v_lp(F,5); p=p_pure(F,5); cnt+=1
    if v<minv[0]: minv=(v,F)
    if p-v>1e-7:
        gaps+=1
        if p-v>maxgap[0]: maxgap=(p-v,(F,round(v,5),round(p,5),[round(t,4) for t in w]))
print('part',part,'families(|F|<=14)',cnt,'with v<p:',gaps,'max gap',maxgap,'min v',minv,flush=True)
