"""Re-implement, in Python, the definitions of lean/LiuHead.lean (Nmn, B, step/elim = Bareiss) and check that
   B m n == c_m c_n ((1/2) delta/(m(m+1)) + W_mn) with MY series-derived W (W_head.json from ref_exact.py),
   and that the Bareiss pivots are exactly the leading principal minors of B (all > 0)."""
import json
from math import comb
from fractions import Fraction as Fr
from flint import fmpz_mat
Wj = {tuple(map(int, k.split(','))): Fr(v) for k, v in json.load(open('W_head.json')).items()}
def choose(n, k): return comb(n, k) if k <= n else 0
def Nmn(m, n): return sum((1 if i % 2 == 0 else -1) * choose(m, i) * choose(max(n - i, 0) + m - 2, max(n - i, 0)) * 2 ** i for i in range(min(m, n) + 1))
def B(m, n): return 2 * (m + 1) * (n - 1) * n * (n + 1) * Nmn(m, n) + (m * (m - 1) ** 2 * (m + 1) * 2 ** (2 * m - 1) if m == n else 0)
c = lambda m: m * (m - 1) * (m + 1) * 2 ** m
idx = range(2, 40)
ok = all(B(m, n) == c(m) * c(n) * ((Fr(1, 2 * m * (m + 1)) if m == n else 0) + Wj[m, n]) for m in idx for n in idx)
print("Lean B(m,n) == c_m c_n ((1/2)D_m delta + W_mn) with referee's W, 2<=m,n<40:", ok, "| B22,B23,B33,N57 =", B(2,2), B(2,3), B(3,3), Nmn(5,7))
M = [[B(m, n) for n in idx] for m in idx]
# Lean's elim
prev = 1; piv = []; exact = True; A = [r[:] for r in M]
while A:
    r = A[0]; r0 = r[0]; piv.append(r0)
    new = []
    for s in A[1:]:
        row = []
        for rj, sj in zip(r[1:], s[1:]):
            num = r0 * sj - s[0] * rj
            if num % prev: exact = False
            row.append(num // prev)
        new.append(row)
    prev = r0; A = new
dets = [int(fmpz_mat(k, k, [M[i][j] for i in range(k) for j in range(k)]).det()) for k in range(1, 39)]
print("Bareiss divisions exact:", exact, "| pivots == leading principal minors:", piv == dets, "| all > 0:", all(p > 0 for p in piv), "| #pivots", len(piv))
