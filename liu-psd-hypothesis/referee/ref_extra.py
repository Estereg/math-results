"""Extra referee checks.
 (i)  end-to-end identity  L(mu) = Q*(mu) + Gram(mu)  for measures with atoms AT 1 and AT 0 (worst case for convergence),
      truncation K -> error should decay like O(1/K) at most.
 (ii) growth of Liu's coefficients O_mn: does sum O_mn x^m y^n converge on all of [0,1]^2 ?
 (iii) the form on the larger space M0=0 only (relevant to how Lemma 11 is used in Liu's Theorem 12).
"""
import mpmath as mp, random
from fractions import Fraction as Fr
from math import comb
mp.mp.dps = 50
def h(t): return mp.mpf(0) if t <= 0 or t >= 1 else -t*mp.log(t)-(1-t)*mp.log(1-t)
I = lambda x, y: x*y*(1+(1-x)*(1-y))
def Wex(m, n):
    return sum((Fr((-1)**i*comb(m, i)*comb(n-i+m-2, n-i), 2**(n-i+m-1)) for i in range(min(m, n)+1)), Fr(0))/(m*(m-1))
KW = 90
Wf = {(m, n): mp.mpf(Wex(m, n).numerator)/Wex(m, n).denominator for m in range(2, KW) for n in range(m, KW)}
def solve_weights(xs, free):
    N = len(xs); A = mp.matrix(2, 2); rhs = mp.matrix(2, 1)
    for a, p in enumerate((1, 2)):
        A[a, 0] = xs[0]**p; A[a, 1] = xs[1]**p
        rhs[a] = -sum(f*x**p for f, x in zip(free, xs[2:]))
    s = mp.lu_solve(A, rhs); return [s[0], s[1]] + free
print("(i) identity with atoms at 1 and 0, only M1=M2=0 imposed")
for xs in ([mp.mpf(1), mp.mpf('0.9'), mp.mpf('0.5'), mp.mpf('0.2'), mp.mpf(0)], [mp.mpf(1), mp.mpf('0.999'), mp.mpf('0.99'), mp.mpf('0.3')],
           [mp.mpf('0.7'), mp.mpf('0.4'), mp.mpf('0.1'), mp.mpf(0)]):
    c = solve_weights(xs, [mp.mpf(3), mp.mpf(-2), mp.mpf(5)][:len(xs)-2])
    M = lambda k: sum(ci*x**k for ci, x in zip(c, xs))
    assert abs(M(1)) < mp.mpf(10)**-40 and abs(M(2)) < mp.mpf(10)**-40
    L = -sum(c[i]*c[j]*h(I(xs[i], xs[j])) for i in range(len(xs)) for j in range(len(xs)))
    for K in (100, 400, 1600):
        mom = [M(k) for k in range(K+2)]
        q = sum(mom[m+1]**2/(m*(m+1)) for m in range(2, K))
        q += sum((1 if m == n else 2)*Wf[m, n]*mom[m+1]*mom[n+1] for m in range(2, KW) for n in range(m, KW))
        g = mp.mpf(0)
        for k in range(2, K):
            # sum_{i=1..k} C(k,i) (int x^k xb^i)^2 = sum_{a,b} c_a c_b (x_a x_b)^k ((1+xb_a xb_b)^k - 1)
            g += sum(c[a]*c[b]*(xs[a]*xs[b])**k*((1+(1-xs[a])*(1-xs[b]))**k-1) for a in range(len(xs)) for b in range(len(xs)))/(k*(k-1))
        R = sum(mom[k]**2/(k*(k-1)) for k in range(3, K))
        print(f"   nodes {[mp.nstr(x,4) for x in xs]} K={K:5d}: L={mp.nstr(L,12)}  L-(Q*+Gram)_K={mp.nstr(L-q-g,5)}   M0={mp.nstr(M(0),4)}  L/R={mp.nstr(L/R,8)}")
print("(ii) growth of Liu's O_mn (exact, from brute-force expansion)")
import subprocess, sys
from flint import fmpq
NM = 41; Z = fmpq(0)
def smul(A, S):
    C = {}
    for (i, j), c in A.items():
        for (u, v), d in S.items():
            if i+u <= NM and j+v <= NM: C[(i+u, j+v)] = C.get((i+u, j+v), Z)+c*d
    return C
Ip = {(1, 1): fmpq(2), (2, 1): fmpq(-1), (1, 2): fmpq(-1), (2, 2): fmpq(1)}
GI = {}; cur = dict(Ip)
for k in range(2, NM+1):
    cur = smul(cur, Ip)
    for key, d in cur.items(): GI[key] = GI.get(key, Z)+d/(k*(k-1))
for n in (10, 20, 30, 40):
    v = GI.get((n, n), Z); print(f"   [x^{n} y^{n}] G(I) = {float(v):.4e}   |.|^(1/(2n)) = {abs(float(v))**(1/(2*n)):.4f}")
print("   => coefficients grow geometrically (radius of convergence of the monomial expansion < 1): Liu's series sum O_mn x^m y^n")
print("      does NOT converge absolutely on [0,1]^2; e.g. sum_{m,n<=N} O_mn at x=y=1 :")
for N in (10, 20, 30, 40):
    print(f"      N={N}: partial sum of G(I)-coefficients at x=y=1 = {float(sum(v for (m,n),v in GI.items() if m<=N and n<=N)):.4e}   (true G(I(1,1)) = 1)")
print("(iii) on the larger space {M0=0} the form is indefinite:")
for a, b in ((0.7, 0.1), (0.9, 0.3), (1.0, 0.5)):
    a_, b_ = mp.mpf(a), mp.mpf(b)
    print(f"   mu = delta_{a} - delta_{b}:  -int int h(I) dmu dmu = {mp.nstr(-(h(I(a_,a_))+h(I(b_,b_))-2*h(I(a_,b_))),8)}")
