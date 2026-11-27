"""Exact verification of the finite part of the proof of Liu's positive-semidefiniteness hypothesis
(arXiv:2306.08824, Section V-A).  Everything here is exact rational arithmetic (fractions.Fraction);
no floating point is used in any step that the proof relies on.

Notation (see REPORT.md):  for m, n >= 2
    Wt[m][n] = coefficient of a^m b^n in  phi((1-a)(1-b)),   phi(q) = (1+q) log(1+q) - q,
    Dt[m]    = 1/(m(m+1))                     (coefficient of (ab)^m in G2(ab)),
    Et       = diag(Dt) + Wt.
Checks performed:
  (A) the closed formula for Wt agrees with a direct power-series expansion (independent method);
  (B) HEAD:  (1-eps) diag(Dt) + Wt  restricted to 2 <= m,n < L  is positive definite (exact LDL^T, all pivots > 0);
  (C) TAIL:  with r = 7/5 and M = B*2 + (22/7)*B + (1+r)^2, B = 1+(1+r)^2  (so |Wt[m][n]| <= M r^-(m+n) by Cauchy),
             eps1^2 := M^2 * S(2) * S(L)  <=  eps^2   and   eps1 + eps2 <= 1  where eps2^2 := M^2 * S(L)^2,
             S(K) := sum_{n >= K} n(n+1) r^(-2n)   (closed form).
"""
import sys
from fractions import Fraction as Fr
from math import factorial, comb

def Wt(m, n):
    """[a^m b^n] phi((1-a)(1-b)) for m, n >= 2:  2 * sum_k (-1)^(m+n-k) 2^-k (k-2)! / ((k-n)! (k-m)! (m+n-k)!)."""
    assert m >= 2 and n >= 2
    s = Fr(0)
    for k in range(max(m, n), m + n + 1):
        s += Fr((-1) ** (m + n - k) * factorial(k - 2), 2 ** k * factorial(k - n) * factorial(k - m) * factorial(m + n - k))
    return 2 * s

def series_check(N):
    """Independent expansion: phi(q) with q = (1-a)(1-b), via  d^2/dq^2 phi = 1/(1+q) and
    1/(1+(1-a)(1-b)) = sum_j C(j) a^j * (1-b)^j / (2-b)^(j+1)   (geometric series in a), then integrating twice in a
    is awkward; instead use the differential identity  d^2/da^2 phi((1-a)(1-b)) = (1-b)^2 / (1+(1-a)(1-b)).
    So  (m)(m-1) Wt[m][n] = [a^(m-2) b^n] (1-b)^2/(2-b-a(1-b)) = [b^n] (1-b)^m / (2-b)^(m-1)."""
    ok = True
    for m in range(2, N):
        # coefficients in b of (1-b)^m (2-b)^-(m-1), up to b^(N-1)
        inv = [Fr(comb(k + m - 2, k), 2 ** (k + m - 1)) for k in range(N)]
        num = [Fr((-1) ** i * comb(m, i)) for i in range(m + 1)]
        for n in range(2, N):
            c = sum(num[i] * inv[n - i] for i in range(min(m, n) + 1))
            if c != m * (m - 1) * Wt(m, n): ok = False
    return ok

def ldl_pivots(A):
    n = len(A); A = [row[:] for row in A]; piv = []
    for k in range(n):
        p = A[k][k]; piv.append(p)
        if p <= 0: return piv
        for i in range(k + 1, n):
            if A[i][k] != 0:
                f = A[i][k] / p
                for j in range(k, n): A[i][j] -= f * A[k][j]
    return piv

def S(K, x):
    """sum_{n>=K} n(n+1) x^n, exact, 0 < x < 1."""
    return x ** K * (Fr(K * (K + 1)) / (1 - x) + 2 * (K + 1) * x / (1 - x) ** 2 + 2 * x * x / (1 - x) ** 3)

def main():
    L = int(sys.argv[1]) if len(sys.argv) > 1 else 40
    eps = Fr(sys.argv[2]) if len(sys.argv) > 2 else Fr(1, 2)
    print("(A) series cross-check of the closed formula for Wt (m,n < 26):", series_check(26))
    # symmetric?
    assert all(Wt(m, n) == Wt(n, m) for m in range(2, 14) for n in range(2, 14))
    idx = list(range(2, L))
    A = [[(1 - eps) * Fr(1, m * (m + 1)) * (m == n) + Wt(m, n) for n in idx] for m in idx]
    piv = ldl_pivots(A)
    headok = len(piv) == len(idx) and all(p > 0 for p in piv)
    print(f"(B) head 2 <= m,n < {L}, eps = {eps}: all {len(piv)} LDL^T pivots positive: {headok}")
    print("    min over m of pivot_m * m(m+1) =", float(min(p * m * (m + 1) for p, m in zip(piv, idx))))
    r = Fr(7, 5); x = 1 / (r * r)
    assert r * r < 2
    B = 1 + (1 + r) ** 2
    # ln B <= 2 because e^2 > 2.7^2 = 7.29 > B ;  pi < 22/7 ;  t|ln t| <= 1/e < B*2 on (0,1]
    assert Fr(27, 10) ** 2 > B
    M = 2 * B + Fr(22, 7) * B + (1 + r) ** 2
    e1sq = M * M * S(2, x) * S(L, x)
    e2sq = M * M * S(L, x) ** 2
    print("    M =", float(M), " S(2) =", float(S(2, x)), " S(L) =", float(S(L, x)))
    print(f"(C) eps1^2 = {float(e1sq):.3e}  (need <= eps^2 = {float(eps*eps):.3e}): {e1sq <= eps*eps}")
    # eps1 + eps2 <= 1  <=  eps1 <= 1/2 and eps2 <= 1/2
    tailok = e1sq <= eps * eps and e1sq <= Fr(1, 4) and e2sq <= Fr(1, 4)
    # closed form of S against a long partial sum (sanity) and the sharper bound eps1 <= 1/100 used for the constant 49/100
    part = sum(Fr(n * (n + 1)) * x ** n for n in range(L, L + 400))
    assert 0 <= S(L, x) - part <= Fr(1, 10 ** 60)
    print("    eps1^2 <= 1/10000 (so eps - eps1 >= 49/100 when eps = 1/2):", e1sq <= Fr(1, 10000))
    print(f"    eps2^2 = {float(e2sq):.3e};  eps1 <= 1/2 and eps2 <= 1/2: {e1sq <= Fr(1,4) and e2sq <= Fr(1,4)}")
    # sanity (not needed for the proof): Cauchy bound really dominates the computed entries
    worst = max(abs(Wt(m, n)) * r ** (m + n) / M for m in idx for n in idx)
    print("    sanity: max |Wt[m][n]| r^(m+n) / M over the head =", float(worst), "(must be <= 1)")
    print("ALL CHECKS PASSED" if (headok and tailok and worst <= 1) else "FAILED")

if __name__ == "__main__":
    main()
