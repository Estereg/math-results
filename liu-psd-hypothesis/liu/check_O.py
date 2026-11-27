"""Tie the proof to Liu's matrix O as he defines it: O[m][n] := coefficient of x^m y^n in the integrand of his (78),
    J(x,y) = xy(1+xb*yb) * log(1 - (x+y-xy)/2) + (1-I) log(1-I),   I = xy(1+xb*yb), xb = 1-x, yb = 1-y.
Exact truncated power-series arithmetic (Fractions).  Checks, for 3 <= m,n < N:
   O[m][n] == Wt[m-1][n-1] + delta_{mn}/(m(m-1)) + Gram[m][n],
where Gram = sum_{k>=2} sum_{i=1..k} C(k,i)/(k(k-1)) g g^T, g = coefficient vector of x^k (1-x)^i,
and that the section 3 <= m,n < N of O is positive definite (exact LDL^T)."""
import sys
from fractions import Fraction as Fr
from math import comb
from verify_psd import Wt, ldl_pivots
N = int(sys.argv[1]) if len(sys.argv) > 1 else 16

def mul(A, B):
    C = {}
    for (i, j), c in A.items():
        for (u, v), d in B.items():
            if i + u < N and j + v < N:
                C[(i + u, j + v)] = C.get((i + u, j + v), Fr(0)) + c * d
    return C
def add(A, B, w=1):
    C = dict(A)
    for k, d in B.items(): C[k] = C.get(k, Fr(0)) + w * d
    return C

one = {(0, 0): Fr(1)}
x = {(1, 0): Fr(1)}; y = {(0, 1): Fr(1)}
xb = {(0, 0): Fr(1), (1, 0): Fr(-1)}; yb = {(0, 0): Fr(1), (0, 1): Fr(-1)}
w = mul(xb, yb)
I = mul(mul(x, y), add(one, w))
z = {(1, 0): Fr(1, 2), (0, 1): Fr(1, 2), (1, 1): Fr(-1, 2)}
# log(1-z) = -sum z^k/k
logterm = {}; zk = dict(one)
for k in range(1, 2 * N):
    zk = mul(zk, z); logterm = add(logterm, zk, Fr(-1, k))
J = mul(I, logterm)
# (1-I)log(1-I) = -I + sum_{k>=2} I^k/(k(k-1))
J = add(J, I, -1); Ik = dict(I)
for k in range(2, N):
    Ik = mul(Ik, I); J = add(J, Ik, Fr(1, k * (k - 1)))
O = lambda m, n: J.get((m, n), Fr(0))
# decomposition
Gram = {}
for k in range(2, N):
    for i in range(1, k + 1):
        g = {k + l: Fr((-1) ** l * comb(i, l)) for l in range(i + 1) if k + l < N}
        for m, gm in g.items():
            for n, gn in g.items():
                Gram[(m, n)] = Gram.get((m, n), Fr(0)) + Fr(comb(k, i), k * (k - 1)) * gm * gn
ok = all(O(m, n) == Wt(m - 1, n - 1) + (Fr(1, m * (m - 1)) if m == n else 0) + Gram.get((m, n), Fr(0))
         for m in range(3, N) for n in range(3, N))
print(f"O[m][n] = Wt[m-1][n-1] + delta/(m(m-1)) + Gram[m][n] for 3 <= m,n < {N}:", ok)
piv = ldl_pivots([[O(m, n) for n in range(3, N)] for m in range(3, N)])
print(f"Liu's section [O]_(3 <= m,n < {N}) positive definite (exact):", len(piv) == N - 3 and all(p > 0 for p in piv))
print("O[3][3], O[3][4], O[4][4] =", O(3, 3), O(3, 4), O(4, 4))
