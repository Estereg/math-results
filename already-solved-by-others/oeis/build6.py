"""Fast(er) builder of the column transfer matrix, cached to M{n}.npz. Uses mirror_tm definitions."""
import sys, itertools, numpy as np, scipy.sparse as sp
from mirror_tm import pairings, column_tangle, initial, final
def build_fast(n):
    S=pairings(2*n); N=len(S); m=2*n
    code=lambda p: sum(x*m**i for i,x in enumerate(p))
    idx={code(p):i for i,p in enumerate(S)}
    T=[]
    for vm in itertools.product((0,1),repeat=n):
        for hm in itertools.product((0,1),repeat=n-1):
            t=column_tangle(n,vm,hm)
            # arrays: tL[j] = target of L port j: value x<m means L port x, x>=m means R port x-m ; same for tR
            enc=lambda q:(q[1] if q[0]=='L' else q[1]+m)
            tL=[enc(t[('L',j)]) for j in range(m)]; tR=[enc(t[('R',j)]) for j in range(m)]
            nLL=sum(1 for x in tL if x<m)   # L ports wired to L ports (must all be traversed)
            nRL=sum(1 for x in tR if x<m)
            T.append((tL,tR,nLL,nRL))
    pw=[m**i for i in range(m)]
    rows=[];cols=[];vals=[]
    for j,p in enumerate(S):
        d={}
        for tL,tR,nLL,nRL in T:
            c=0; used=0
            for i in range(m):
                x=tR[i]
                while x<m:
                    used+=1; x=tL[p[x]]
                c+=(x-m)*pw[i]
            # every L port must lie on a strand reaching R; each strand is traced from both of its R ends, so every covered L port is counted exactly once
            if used!=m: continue
            d[c]=d.get(c,0)+1
        for c,k in d.items(): rows.append(idx[c]); cols.append(j); vals.append(k)
        if len(rows)>2_000_000 or j==N-1:
            yield np.array(rows,dtype=np.int32),np.array(cols,dtype=np.int32),np.array(vals,dtype=np.int64)
            rows=[];cols=[];vals=[]
if __name__=='__main__':
    n=int(sys.argv[1])
    R=[];C=[];V=[]
    for r,c,v in build_fast(n): R.append(r);C.append(c);V.append(v)
    S=pairings(2*n); N=len(S)
    M=sp.coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(N,N)).tocsr()
    sp.save_npz(f'M{n}.npz',M)
    print(n,N,M.nnz,int(M.sum()))
