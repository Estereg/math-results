import sys, numpy as np
from mirror_tm import matrix
p=2147483629
def krylov_dim(A,x):
    """dimension of span{A^j x} mod p (incremental elimination)"""
    basis=[]; piv=[]
    w=x%p
    while True:
        r=w.copy()
        for b,pv in zip(basis,piv):
            c=r[pv]
            if c: r=(r-c*b)%p
        nz=np.nonzero(r)[0]
        if len(nz)==0: return len(basis)
        pv=nz[0]; inv=pow(int(r[pv]),p-2,p); r=(r*inv)%p
        basis.append(r); piv.append(pv)
        w=A.dot(w)%p
n=int(sys.argv[1])
S,M,v,u=matrix(n)
v=v.astype(np.int64); u=u.astype(np.int64)
print(n,len(S),'right',krylov_dim(M,v),'left',krylov_dim(M.T.tocsr(),u))
