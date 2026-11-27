"""A402341: a(n) = central coefficient of (1+x+...+x^15)^n.
Conjecture (OEIS): for even n, v_2(a(n)) = A000120(15*n/2)  (binary weight of 15n/2).

Proof structure (see REPORT.md):  with u = y+1/y,   y^-15 * P(y^2) = u^15 * (1 + 2*rho(v)),  v = u^-2,
rho in v*Z[v] of degree 7.  For even n, N = 15n/2:
   a(n)/C(2N,N) = 1 + sum_{i>=1} sum_{d=i..7i}  E(i,d;n) / odd(n,d),
   E(i,d;n) = C(n,i) * 2^(i-d) * [v^d]rho^i * N(N-1)...(N-d+1),     odd(n,d) = prod_{t<d} (2N-2t-1).
Claim: v_2(E(i,d;n)) >= 1 for all i >= 1, all d, all even n >= 2.
  * i >= 6: v_2 >= i - s_2(d) >= 1  because d <= 7i < 2^i - 1  (pure inequality, proved in the report).
  * i <= 5: finite exact check below: m -> E(i,d;2m) is a polynomial of degree i+d in m; it is checked to
    take values in 2*Z_(2) at m = 0..i+d, hence (Newton forward differences) at all integers m.
This script performs the finite check exactly and re-verifies the conjecture directly for n <= NMAX.
"""
from fractions import Fraction as F
from math import comb
import sys

def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]+=x*y
    return r
# Q(u)=u(u^2-2)(u^4-4u^2+2)(u^8-8u^6+20u^4-16u^2+2);  Q/u^15 as polynomial in v=u^-2:
f1=[1,-2]; f2=[1,-4,2]; f3=[1,-8,20,-16,2]
G=polymul(polymul(f1,f2),f3)          # 1 + 2*rho(v)
assert G[0]==1 and all(c%2==0 for c in G[1:]) and len(G)==8
rho=[0]+[c//2 for c in G[1:]]
# sanity: T_{j+1}=T_j^2-2 with T_0=u: check Q(u) = sum of y^e, e odd in [-15,15], via numeric y
y=F(3,2); u=y+1/y
assert u*(u**2-2)*(u**4-4*u**2+2)*(u**8-8*u**6+20*u**4-16*u**2+2)==sum(y**e for e in range(-15,16,2))
v=1/u**2
assert u**15*sum(c*v**k for k,c in enumerate(G))==sum(y**e for e in range(-15,16,2))

def v2(q):
    q=F(q)
    if q==0: return 10**9
    a,b=q.numerator,q.denominator; k=0
    while a%2==0: a//=2;k+=1
    while b%2==0: b//=2;k-=1
    return k
def falling(N,d):
    r=1
    for t in range(d): r*=(N-t)
    return r
def E(i,d,n,rp):
    N=15*n//2
    return F(comb(n,i)*rp[d]*falling(N,d)*2**i, 2**d)

# ---- finite check for i <= 5
worst=None
rp=[1]
for i in range(1,6):
    rp=polymul(rp,rho)                 # rho^i
    for d in range(i,7*i+1):
        if rp[d]==0: continue
        vals=[v2(E(i,d,2*m,rp)) for m in range(0,i+d+1)]
        mn=min(vals)
        assert mn>=1, (i,d,vals)
        if worst is None or mn<worst[0]: worst=(mn,i,d)
print("finite check i<=5 passed; minimal 2-adic valuation over sample points:",worst)
# ---- inequality 7i < 2^i - 1 for the range where it is used as base of the induction
assert all(7*i<2**i-1 for i in range(6,200))
# ---- exact expansion identity a(n) = sum_d c_d(n) C(15n-2d, 15n/2-d) and direct test of the conjecture
def a(n):
    if n==0: return 1
    h=15*n//2
    return sum((-1)**j*comb(n,j)*comb(n-1+h-16*j,n-1) for j in range(h//16+1))
def a_def(n):
    p=[1]
    for _ in range(n): p=polymul(p,[1]*16)
    return max(p)
assert [a(n) for n in range(8)]==[a_def(n) for n in range(8)]==[1,1,16,192,2736,39280,577744,8582336]
for n in (2,4,6,10):
    Gn=[1]
    for _ in range(n): Gn=polymul(Gn,G)
    assert a(n)==sum(c*comb(15*n-2*d,15*n//2-d) for d,c in enumerate(Gn))
NMAX=int(sys.argv[1]) if len(sys.argv)>1 else 400
bad=[n for n in range(2,NMAX+1,2) if v2(a(n))!=bin(15*n//2).count('1')]
print("direct check of v_2(a(n)) = s_2(15n/2) for even n <=",NMAX,": counterexamples:",bad)
