"""Exact, reproducible proof of the row conjectures of A400778 for n = 2..6.

For each n:
 1. M = column transfer matrix on pairings of 2n strand ends, v0 = first column, u = closing functional,
    so that T(n,k) = u . M^(k-1) . v0  (k >= 1)  [by construction, see REPORT.md].
 2. w_j = M^j v0 computed with exact Python integers.
 3. An exact integer relation  sum_{j=0..D} c_j w_j = 0  (c_D != 0) is found (rational solve on D pivot
    coordinates) and then VERIFIED on every coordinate with exact integers.
    Multiplying by u M^i gives  sum_j c_j T(n,k+j) = 0 for all k >= 1.
 4. The conjectured recurrence q is verified for D consecutive indices starting from the first index
    for which it is claimed; since t_k = q applied to T also satisfies the order-D recurrence of step 3,
    it vanishes for all later k.
"""
import sys, itertools
from fractions import Fraction
import numpy as np, scipy.sparse as sp
from mirror_tm import pairings, column_tangle, initial, final, matrix

P=2147483629
def load(n):
    if n<=5:
        S,M,v,u=matrix(n); return M,[int(x) for x in v],[int(x) for x in u]
    S=pairings(2*n); idx={p:i for i,p in enumerate(S)}
    M=sp.load_npz(f'M{n}.npz').tocsr()
    v=[0]*len(S)
    for k,c in initial(n,idx,None,None).items(): v[k]=c
    u=[0]*len(S)
    for k,c in final(n,S).items(): u[k]=c
    return M,v,u

def exact_matvec(M,w):
    ip=M.indptr.tolist(); ix=M.indices.tolist(); da=M.data.tolist()
    return [sum(da[t]*w[ix[t]] for t in range(ip[i],ip[i+1])) for i in range(M.shape[0])]

def krylov_rank_modp(W):
    """rank mod P of the list of integer vectors W (in order); returns (rank, pivot coordinates)"""
    basis=[];piv=[]
    for w in W:
        r=np.array([x%P for x in w],dtype=np.int64)
        for b,pv in zip(basis,piv):
            c=r[pv]
            if c: r=(r-c*b)%P
        nz=np.nonzero(r)[0]
        if len(nz)==0: break
        pv=int(nz[0]); r=(r*pow(int(r[pv]),P-2,P))%P
        basis.append(r);piv.append(pv)
    return len(basis),piv

def solve_exact(A,b):
    """solve square system A x = b over Q (Fractions), Gaussian elimination"""
    D=len(A); A=[[Fraction(x) for x in row]+[Fraction(y)] for row,y in zip(A,b)]
    for c in range(D):
        pr=next(r for r in range(c,D) if A[r][c]!=0)
        A[c],A[pr]=A[pr],A[c]
        inv=1/A[c][c]; A[c]=[x*inv for x in A[c]]
        for r in range(D):
            if r!=c and A[r][c]!=0:
                f=A[r][c]; A[r]=[x-f*y for x,y in zip(A[r],A[c])]
    return [A[r][D] for r in range(D)]

CONJ={ # n: (list q so that T(k) = sum q[i]*T(k-1-i), first k claimed, description)
 2:([4],2,"T(2,k) = 4^(k-1)  <=>  T(2,1)=1 and T(2,k)=4*T(2,k-1), k>=2"),
 3:([16,-16],3,"T(3,k) = 4^(k-1)*A001353(k)  <=>  T(3,1)=1, T(3,2)=16, T(3,k)=16*T(3,k-1)-16*T(3,k-2), k>=3"),
 4:([64,-512],4,"T(4,k) = 64*T(4,k-1) - 512*T(4,k-2) for k >= 4"),
 5:([256,-11776,65536,-65536],6,"T(5,k) = 256*T(5,k-1) - 11776*T(5,k-2) + 65536*T(5,k-3) - 65536*T(5,k-4) for k >= 6"),
 6:([1024,-237568,12582912,-150994944],6,"T(6,k) = 1024*T(6,k-1) - 237568*T(6,k-2) + 12582912*T(6,k-3) - 150994944*T(6,k-4) for k >= 6"),
}
def main(ns):
    for n in ns:
        M,v,u=load(n); N=M.shape[0]
        q,k0,desc=CONJ[n]
        print(f"=== n={n}: {N} states, nnz={M.nnz}"); sys.stdout.flush()
        W=[v]
        # grow Krylov sequence until dependent mod P
        while True:
            rk,piv=krylov_rank_modp(W)
            if rk<len(W): break
            for _ in range(4): W.append(exact_matvec(M,W[-1]))
        D=rk
        # exact relation: w_D = sum_{j<D} x_j w_j, solved on the pivot coordinates
        A=[[W[j][pv] for j in range(D)] for pv in piv]; b=[W[D][pv] for pv in piv]
        x=solve_exact(A,b)
        den=1
        for f in x: den=den*f.denominator//__import__('math').gcd(den,f.denominator)
        c=[-int(f*den) for f in x]+[den]      # sum_j c[j] w_j = 0
        ok=all(sum(c[j]*W[j][i] for j in range(D+1))==0 for i in range(N))
        print(f"Krylov dimension D={D}; exact relation sum c_j M^j v0 = 0 with c={c}; verified on all {N} coordinates: {ok}")
        assert ok and c[-1]!=0
        # terms from the definition
        need=k0+D+len(q)+2
        while len(W)<need: W.append(exact_matvec(M,W[-1]))
        T=[None]+[sum(a*b for a,b in zip(u,w) if a) for w in W]   # T[k], k>=1
        print("T(n,1..):",T[1:12])
        # T satisfies the certified recurrence (sanity; it is implied)
        assert all(sum(c[j]*T[k+j] for j in range(D+1))==0 for k in range(1,len(T)-D))
        # conjectured recurrence on D consecutive indices k0..k0+D-1
        assert k0-len(q)>=1
        tk=[T[k]-sum(q[i]*T[k-1-i] for i in range(len(q))) for k in range(k0,k0+D)]
        print(f"conjecture: {desc}\n  residuals t_k for k={k0}..{k0+D-1}: {tk}")
        assert all(t==0 for t in tk)
        if n==2: assert T[1]==1
        if n==3: assert T[1]==1 and T[2]==16
        # is k0 sharp?
        if k0-1-len(q)>=1:
            print("  residual at k0-1:",T[k0-1]-sum(q[i]*T[k0-2-i] for i in range(len(q))))
        print("  PROVED for all k >=",k0); sys.stdout.flush()
if __name__=='__main__':
    main([int(a) for a in sys.argv[1:]] or [2,3,4,5])
