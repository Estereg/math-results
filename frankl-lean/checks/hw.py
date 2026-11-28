"""HW: exists w in simplex(U) such that every up-set V of (F, subset) has  sum_{A in V} (2 w(A) - 1) >= 0.
LP (exact dual of the closure constraints):  maximize t  s.t.  for every member S:
     2 w(S) - 1 - t + sum_{B covers-or-above S} y[S,B] - sum_{A below S} y[A,S] >= 0,   y >= 0, w >= 0, sum w = 1.
(y[A,B] = part of A's deficit paid by its superset B; only cover relations are needed since flows compose.)
t* >= 0  <=>  HW holds.  t* is the best achievable hereditary margin.
"""
import numpy as np, sys, random
from scipy.optimize import linprog
def closure(gens):
    F={0}
    for g in gens: F|={a|g for a in F}
    return sorted(F)
def covers(F):
    Fs=set(F); out=[]
    for a in F:
        ups=[b for b in F if b!=a and (a&b)==a]
        for b in ups:
            if not any(c!=b and (c&b)==c for c in ups): out.append((a,b))
    return out
def hw_margin(F,n):
    idx={a:i for i,a in enumerate(F)}; cov=covers(F); m=len(F); ne=len(cov)
    # variables: w_0..w_{n-1}, y_e, t   ; maximize t
    nv=n+ne+1; c=np.zeros(nv); c[-1]=-1
    A=np.zeros((m,nv)); b=np.zeros(m)
    for a,i in idx.items():
        # -(2w(S) - 1 - t + out - in) <= 0   ->  -2w(S) + t - out + in <= -1
        for x in range(n):
            if (a>>x)&1: A[i,x]=-2
        A[i,-1]=1; b[i]=-1
    for e,(a,bb) in enumerate(cov):
        A[idx[a],n+e]-=1; A[idx[bb],n+e]+=1
    Aeq=np.zeros((1,nv)); Aeq[0,:n]=1
    res=linprog(c,A_ub=A,b_ub=b,A_eq=Aeq,b_eq=[1],bounds=[(0,None)]*(n+ne)+[(None,None)],method='highs')
    return (-res.fun, res.x[:n]) if res.status==0 else (None,None)
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='c5':
        F=closure([6,9,12,17,18]); t,w=hw_margin(F,5); print('C5 family |F|=',len(F),'t*=',t,'w=',np.round(w,4))
    elif mode=='all5':
        fams=np.fromfile('fam5.bin',dtype=np.uint64); k=int(sys.argv[2]); random.seed(int(sys.argv[3]))
        worst=(9,None); bad=0
        for i in random.sample(range(len(fams)),k):
            f=int(fams[i]); F=[m for m in range(32) if (f>>m)&1]
            if len(F)<2: continue
            t,w=hw_margin(F,5)
            if t<worst[0]: worst=(t,F)
            if t<-1e-9: bad+=1; print('HW FAILS',t,F)
        print('sample',k,'violations',bad,'min t*',worst)
    elif mode=='adv':
        n=int(sys.argv[2]); restarts=int(sys.argv[3]); random.seed(int(sys.argv[4])); cap=int(sys.argv[5]) if len(sys.argv)>5 else 70
        def rg():
            p=random.uniform(0.15,0.8); return sum(1<<b for b in range(n) if random.random()<p)
        best=(9,None)
        for r in range(restarts):
            g=[x for x in (rg() for _ in range(random.randint(3,8))) if x]
            if not g: continue
            F=closure(g)
            if len(F)<3 or len(F)>cap: continue
            cur,_=hw_margin(F,n)
            for it in range(150):
                h=list(g); op=random.randrange(4)
                if op==0 and len(h)>1: h.pop(random.randrange(len(h)))
                elif op==1:
                    x=rg()
                    if x: h.append(x)
                else:
                    i=random.randrange(len(h)); h[i]^=1<<random.randrange(n)
                    if not h[i]: continue
                G=closure(h)
                if len(G)<3 or len(G)>cap: continue
                v,_=hw_margin(G,n)
                if v is not None and v<=cur: cur,g=v,h
            if cur<best[0]:
                best=(cur,g); print('best t*=%.6f n=%d |F|=%d gens=%s'%(cur,n,len(closure(g)),g),flush=True)
            if cur<-1e-9: print('HW VIOLATION'); break
        print('adv done',best)
