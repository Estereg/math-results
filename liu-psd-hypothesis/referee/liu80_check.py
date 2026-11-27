"""Is Liu's printed (80) the coefficient of x^m y^n in log(1-I)?  Compare with the direct formula
   [x^m y^n] log(1-I) = -(-1)^(m+n) sum_k (1/k) sum_j C(k,j) C(j,m-k) C(j,n-k)."""
from math import comb
from fractions import Fraction as Fr
def C(n,k): return comb(n,k) if 0<=k<=n else 0
def direct(m,n): return -(-1)**(m+n)*sum(Fr(sum(C(k,j)*C(j,m-k)*C(j,n-k) for j in range(k+1)),k) for k in range(1,min(m,n)+1))
def liu80(m,n):
    s=Fr(0)
    for k in range(max(-(-max(m,n)//2),1),min(m,n)+1):
        s+=Fr(sum(C(k,d+3*k-m-n)*C(m+n-d-2*k,m-k-d)*C(n-k,d) for d in range(max(m+n-3*k,0),min(m,n)-k+1)),k)
    return (-1)**(m+n+1)*s
alt=lambda m,n: -(-1)**(m+n)*sum(Fr(C(k,m-k)*C(k,n-k),k) for k in range(1,min(m,n)+1))
for (m,n) in [(1,1),(2,2),(2,3),(3,3),(4,5)]:
    print((m,n),"direct",direct(m,n),"liu80 as printed",liu80(m,n),"coef of log(1-xy(1-x)(1-y))",alt(m,n))
