"""Referee re-derivation (independent code; nothing imported from the files under review).
Exact rational arithmetic with python-flint fmpq.

 (a) brute-force bivariate Taylor expansion of Liu's integrand (78)
        J(x,y) = I*log(1-(x+y-xy)/2) + (1-I)*log(1-I),   I = xy(1+(1-x)(1-y))
     up to degree NMAX in each variable -> O[m][n]
 (b) Liu's own closed formulas (79), (80) -> O_liu[m][n]; compare with (a)
 (c) W[m][n] = [a^m b^n] phi((1-a)(1-b)), phi(q)=(1+q)log(1+q)-q, by my own series arithmetic,
     compared with the report's two closed formulas
 (d) report's Theorem-2 identity  O[m][n] = W[m-1][n-1] + delta/(m(m-1)) + Gram[m][n], 3<=m,n<=NMAX
 (e) head matrix (1/2)D + W on 2<=m,n<L : exact LDL^T pivots, exact Sylvester minors
 (f) sections of Liu's [O]_{3<=m,n<=NMAX}: exact LDL^T
 (g) tail constants
"""
import sys
from math import comb, factorial
from flint import fmpq, fmpq_mat

NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 41   # indices 0..NMAX
Z = fmpq(0)

# ---------- truncated bivariate series as dict {(i,j): fmpq}, degrees <= NMAX in each variable ----------
def smul(A, S):
    """A times sparse S"""
    C = {}
    for (i, j), c in A.items():
        for (u, v), d in S.items():
            if i + u <= NMAX and j + v <= NMAX:
                k = (i + u, j + v)
                C[k] = C.get(k, Z) + c * d
    return C

def axpy(A, B, w):
    for k, d in B.items():
        A[k] = A.get(k, Z) + w * d

I_poly = {(1, 1): fmpq(2), (2, 1): fmpq(-1), (1, 2): fmpq(-1), (2, 2): fmpq(1)}   # xy(2-x-y+xy)
assert I_poly == smul(smul({(1, 1): fmpq(1)}, {(0, 0): fmpq(2), (1, 0): fmpq(-1)}), {(0, 0): fmpq(1)}) | I_poly  # trivial guard
z_poly = {(1, 0): fmpq(1, 2), (0, 1): fmpq(1, 2), (1, 1): fmpq(-1, 2)}

# log(1-z) = -sum_{k>=1} z^k/k ; z has total degree >=1 per factor, so k <= 2*NMAX suffices
logz = {}
cur = {(0, 0): fmpq(1)}
for k in range(1, 2 * NMAX + 1):
    cur = smul(cur, z_poly)
    axpy(logz, cur, fmpq(-1, k))
# log(1-I) = -sum I^k/k ; I^k has x-degree >= k
logI = {}
cur = {(0, 0): fmpq(1)}
Ipow = {}
for k in range(1, NMAX + 1):
    cur = smul(cur, I_poly)
    Ipow[k] = cur
    axpy(logI, cur, fmpq(-1, k))
J = smul(logz, I_poly)                 # I*log(1-z)
axpy(J, logI, fmpq(1))                 # + log(1-I)
axpy(J, smul(logI, I_poly), fmpq(-1))  # - I*log(1-I)
O = lambda m, n: J.get((m, n), Z)
print(f"(a) expanded Liu's integrand (78) to degree {NMAX}; O[3][3],O[3][4],O[4][4],O[2][2] =", O(3, 3), O(3, 4), O(4, 4), O(2, 2))
print("    symmetric:", all(O(m, n) == O(n, m) for m in range(NMAX + 1) for n in range(NMAX + 1)))

# ---------- (b) Liu's formulas (79), (80) ----------
def C(n, k):
    return comb(n, k) if 0 <= k <= n else 0
def liu79(m, n):
    s = Z
    for k in range(max(m, n), m + n + 1):
        if k == 0: continue
        s += fmpq((-1) ** (m + n - k) * C(k, k - n) * C(n, k - m), k * 2 ** k)
    return -s
def liu80(m, n):
    s = Z
    lo = -(-max(m, n) // 2)
    for k in range(max(lo, 1), min(m, n) + 1):
        t = 0
        for d in range(max(m + n - 3 * k, 0), min(m, n) - k + 1):
            t += C(k, d + 3 * k - m - n) * C(m + n - d - 2 * k, m - k - d) * C(n - k, d)
        s += fmpq(t, k)
    return (-1) ** (m + n + 1) * s
ok79 = all(liu79(m, n) == logz.get((m, n), Z) for m in range(NMAX + 1) for n in range(NMAX + 1) if m + n > 0)
bad80 = [(m, n) for m in range(NMAX + 1) for n in range(NMAX + 1) if liu80(m, n) != logI.get((m, n), Z)]
print("(b) Liu (79) == brute-force coefficients of log(1-(x+y-xy)/2):", ok79)
print("    Liu (80) == brute-force coefficients of log(1-I): mismatches:", len(bad80), bad80[:6])

# ---------- (c) W ----------
p_poly = {(1, 0): fmpq(1), (0, 1): fmpq(1), (1, 1): fmpq(-1)}
# phi(q) with 1+q = 2-p:  (2-p)*(log 2 + log(1-p/2)) - (1-p); coefficients with m,n>=2 do not see log 2 (p has no a^2 terms.. p is
# of degree 1 in each variable, so (2-p)*log2 touches only degrees <=1).  Non-log part:
logp = {}
cur = {(0, 0): fmpq(1)}
for k in range(1, 2 * NMAX + 1):
    cur = smul(cur, p_poly)
    axpy(logp, cur, fmpq(-1, k * 2 ** k))
Wser = {}
axpy(Wser, logp, fmpq(2)); axpy(Wser, smul(logp, p_poly), fmpq(-1))
def W(m, n): return Wser.get((m, n), Z)
def W_rep1(m, n):   # report Step 3, first formula
    return sum((fmpq((-1) ** i * comb(m, i) * comb(n - i + m - 2, n - i), 2 ** (n - i + m - 1)) for i in range(min(m, n) + 1)), Z) / (m * (m - 1))
def W_rep2(m, n):   # report Step 3, second formula
    return 2 * sum((fmpq((-1) ** (m + n - k) * factorial(k - 2), 2 ** k * factorial(k - n) * factorial(k - m) * factorial(m + n - k))
                    for k in range(max(m, n), m + n + 1)), Z)
okW = all(W(m, n) == W_rep1(m, n) == W_rep2(m, n) for m in range(2, NMAX + 1) for n in range(2, NMAX + 1))
print(f"(c) my series W == report formula 1 == report formula 2 for 2<=m,n<={NMAX}:", okW)
print("    W[2][2], W[2][3], W[3][3] =", W(2, 2), W(2, 3), W(3, 3))

# ---------- (d) decomposition of O ----------
Gram = {}
for k in range(2, NMAX + 1):
    for i in range(1, k + 1):
        g = {k + l: (-1) ** l * comb(i, l) for l in range(i + 1) if k + l <= NMAX}
        w = fmpq(comb(k, i), k * (k - 1))
        for m, gm in g.items():
            for n, gn in g.items():
                Gram[(m, n)] = Gram.get((m, n), Z) + w * gm * gn
okO = all(O(m, n) == W(m - 1, n - 1) + (fmpq(1, m * (m - 1)) if m == n else Z) + Gram.get((m, n), Z)
          for m in range(3, NMAX + 1) for n in range(3, NMAX + 1))
print(f"(d) O[m][n] == W[m-1][n-1] + delta/(m(m-1)) + Gram[m][n] for 3<=m,n<={NMAX}:", okO)
# rows m=2 of O (irrational: involve log 2?) -- in J as computed log2 does not appear because (78) has log(1-z) only
print("    note O[2][n] rational here, O[2][2..5] =", [str(O(2, n)) for n in range(2, 6)])

# ---------- (e) head ----------
def ldl(A):
    n = len(A); A = [r[:] for r in A]; piv = []
    for k in range(n):
        p = A[k][k]; piv.append(p)
        if not p > 0: return piv, False
        for i in range(k + 1, n):
            f = A[i][k] / p
            if f != 0:
                for j in range(k, n): A[i][j] = A[i][j] - f * A[k][j]
    return piv, True
def head(L, c):
    idx = list(range(2, L))
    return idx, [[W(m, n) + (c * fmpq(1, m * (m + 1)) if m == n else Z) for n in idx] for m in idx]
for L in (28, 40, min(NMAX + 1, 42)):
    idx, A = head(L, fmpq(1, 2))
    piv, ok = ldl(A)
    print(f"(e) head (1/2)D+W, 2<=m,n<{L}: LDL^T all pivots >0: {ok}; min pivot*m(m+1) = {float(min(p*m*(m+1) for p,m in zip(piv,idx))):.6f}")
idx, A = head(40, fmpq(1, 2))
Am = fmpq_mat(len(idx), len(idx), [A[i][j] for i in range(len(idx)) for j in range(len(idx))])
mins = [fmpq_mat(k, k, [A[i][j] for i in range(k) for j in range(k)]).det() for k in range(1, len(idx) + 1)]
print("    Sylvester: all 38 leading principal minors > 0:", all(d > 0 for d in mins), " symmetric:", all(A[i][j] == A[j][i] for i in range(38) for j in range(38)))
# smallest c for which the head cD+W is still PD (bisection, exact tests) -> how much slack
lo, hi = fmpq(0), fmpq(1, 2)
for _ in range(20):
    mid = (lo + hi) / 2
    if ldl(head(40, mid)[1])[1]: hi = mid
    else: lo = mid
print(f"    head cD+W (L=40) is PD for c={float(hi):.6f}, not PD for c={float(lo):.6f}  => lambda_min(1+X_HH) ~ {1-float(hi):.6f}")

# ---------- (f) Liu's matrix sections ----------
for a in (3, 2):
    idxO = list(range(a, NMAX + 1))
    piv, ok = ldl([[O(m, n) for n in idxO] for m in idxO])
    print(f"(f) Liu's [O]_({a}<=m,n<={NMAX}) positive definite by exact LDL^T: {ok}  (pivots computed: {len(piv)})")

# ---------- (g) tail ----------
r = fmpq(7, 5); x0 = 1 / (r * r)
def S(K): return x0 ** K * (fmpq(K * (K + 1)) / (1 - x0) + 2 * (K + 1) * x0 / (1 - x0) ** 2 + 2 * x0 ** 2 / (1 - x0) ** 3)
# independent check of closed form: S(K)-S(K+1) == K(K+1)x0^K  and S(K)->0
print("(g) S(K)-S(K+1) == K(K+1) x0^K for K<200:", all(S(K) - S(K + 1) == K * (K + 1) * x0 ** K for K in range(0, 200)))
Bc = 1 + (1 + r) ** 2
Mc = 2 * Bc + fmpq(22, 7) * Bc + (1 + r) ** 2
print("    B =", Bc, " M =", Mc, "=", float(Mc), "; M == 7092/175:", Mc == fmpq(7092, 175))
for L in (28, 30, 40):
    e1 = Mc * Mc * S(2) * S(L); e2 = Mc * Mc * S(L) ** 2
    print(f"    L={L}: eps1^2 <= {float(e1):.4e}, eps2^2 <= {float(e2):.4e}; eps1^2<=1/10000: {e1 <= fmpq(1,10000)}; eps1^2<1/4: {e1 < fmpq(1,4)}")
# Cauchy bound really holds on computed coefficients
worst = max(abs(W(m, n)) * r ** (m + n) / Mc for m in range(2, NMAX + 1) for n in range(2, NMAX + 1))
print("    max |W[m][n]| (7/5)^(m+n) / M over 2<=m,n<=NMAX =", float(worst))
# actual Hilbert-Schmidt pieces inside the computed range (for information)
hs = sum(float(W(m, n)) ** 2 * m * (m + 1) * n * (n + 1) for m in range(2, 40) for n in range(40, NMAX + 1))
print("    actual sum_{m<40<=n<=NMAX} X_mn^2 =", hs)
# dump head for comparison with the Lean matrix
import json
json.dump({f"{m},{n}": str(W(m, n)) for m in range(2, 40) for n in range(2, 40)}, open("W_head.json", "w"))
