"""Transcription of Liu's frankl7.m (exact rationals) vs the true Taylor matrix O of the integrand of (78).

Source: J. Liu's posted Matlab code https://jingbol.web.illinois.edu/frankl7.m, cited in arXiv:2306.08824.
Only the formulas needed for this check are transcribed; Liu's code itself is not redistributed here."""
from math import comb
from fractions import Fraction as Fr
Dim = 27
def C_(n,k): return comb(n,k) if 0<=k<=n else 0
Cc = {(m,n): -sum(Fr((-1)**(m+n-k)*C_(k,k-n)*C_(n,k-m), k*2**k) for k in range(max(m,n), m+n+1)) for m in range(1,Dim+1) for n in range(1,Dim+1)}
def Dliu(m,n):
    s = Fr(0)
    for k in range(-(-max(m,n)//2), min(m,n)+1):
        s -= Fr(sum((-1)**(m+n)*C_(k,d+3*k-m-n)*C_(m+n-2*k-d,m-k-d)*C_(n-k,d) for d in range(max(m+n-3*k,0), min(m,n)-k+1)), k)
    return s
def Dtrue(m,n):   # coefficients of log(1-I), I = xy(1+(1-x)(1-y))
    return -(-1)**(m+n)*sum(Fr(sum(C_(k,j)*C_(j,m-k)*C_(j,n-k) for j in range(k+1)),k) for k in range(1,min(m,n)+1))
def assemble(Dfun):
    O = {}
    def add(i,j,v): O[(i,j)] = O.get((i,j),Fr(0))+v
    for m in range(1,Dim+1):
        for n in range(1,Dim+1):
            c = Cc[m,n]; d = Dfun(m,n)
            add(m+1,n+1,2*c); add(m+2,n+1,-c); add(m+1,n+2,-c); add(m+2,n+2,c)
            add(m,n,d); add(m+1,n+1,-2*d); add(m+2,n+1,d); add(m+1,n+2,d); add(m+2,n+2,-d)
    return O
Ol = assemble(Dliu); Ot = assemble(Dtrue)
def ldl_ok(A):
    n=len(A); A=[r[:] for r in A]
    for k in range(n):
        p=A[k][k]
        if p<=0: return False,k
        for i in range(k+1,n):
            f=A[i][k]/p
            for j in range(k,n): A[i][j]-=f*A[k][j]
    return True,n
print("Liu-code O vs true O, entries (3,3),(3,4),(4,4):", [str(Ol[k]) for k in ((3,3),(3,4),(4,4))], "vs", [str(Ot[k]) for k in ((3,3),(3,4),(4,4))])
print("number of differing entries in 3..Dim:", sum(Ol[(m,n)]!=Ot[(m,n)] for m in range(3,Dim+1) for n in range(3,Dim+1)), "of", (Dim-2)**2)
for nm,O in (("Liu code (printed (80))",Ol),("true (78)",Ot)):
    idx=range(3,Dim+1)
    print(nm, ": section 3..Dim positive definite (exact LDL):", ldl_ok([[O[(m,n)] for n in idx] for m in idx]))
