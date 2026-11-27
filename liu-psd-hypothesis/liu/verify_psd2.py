"""Second, independent implementation of check (B) (python-flint exact rationals, Sylvester criterion via exact
determinants of all leading principal minors) using the OTHER formula for the Taylor coefficients:
    Wt[m][n] = 1/(m(m-1)) * [b^n] (1-b)^m (2-b)^-(m-1).
Also re-derives the Taylor coefficients a third way, from the definition, with exact power-series arithmetic:
    phi(q) = (1+q)log(1+q) - q,  q = (1-a)(1-b) = 1 - p,  p = a + b - ab,
    phi = (2 log 2 - 1) - (log 2) p + sum_{k>=2} p^k / (k(k-1) 2^(k-1)).
"""
import sys
from math import comb
from flint import fmpq, fmpq_mat

def Wt2(m, n):
    s = fmpq(0)
    for i in range(min(m, n) + 1):
        k = n - i
        s += fmpq((-1) ** i * comb(m, i) * comb(k + m - 2, k), 2 ** (k + m - 1))
    return s / (m * (m - 1))

def Wt3_table(N):
    """coefficients [a^m b^n], m,n < N, of sum_{k>=2} p^k/(k(k-1)2^(k-1)), p = a+b-ab, by repeated polynomial
    multiplication truncated at degree < N in each variable (terms with k > 2N-2 cannot contribute)."""
    P = {(1, 0): fmpq(1), (0, 1): fmpq(1), (1, 1): fmpq(-1)}
    cur = dict(P); tab = {}
    for k in range(2, 2 * N):
        nxt = {}
        for (i, j), c in cur.items():
            for (u, v), d in P.items():
                if i + u < N and j + v < N:
                    nxt[(i + u, j + v)] = nxt.get((i + u, j + v), fmpq(0)) + c * d
        cur = nxt
        w = fmpq(1, k * (k - 1) * 2 ** (k - 1))
        for key, c in cur.items():
            tab[key] = tab.get(key, fmpq(0)) + c * w
    return tab

L = int(sys.argv[1]) if len(sys.argv) > 1 else 40
eps = fmpq(1, 2)
t3 = Wt3_table(14)
print("third derivation agrees (2<=m,n<14):", all(t3.get((m, n), fmpq(0)) == Wt2(m, n) for m in range(2, 14) for n in range(2, 14)))
idx = list(range(2, L))
A = fmpq_mat(len(idx), len(idx), [((1 - eps) * fmpq(1, m * (m + 1)) if m == n else fmpq(0)) + Wt2(m, n) for m in idx for n in idx])
ok = True
for k in range(1, len(idx) + 1):
    sub = fmpq_mat(k, k, [A[i, j] for i in range(k) for j in range(k)])
    if not sub.det() > 0: ok = False
print(f"all {len(idx)} leading principal minors of (1-eps)D + W (2<=m,n<{L}, eps=1/2) are > 0:", ok)
