"""Literal transcription of Liu's frankl7.m (Dim=27) in exact arithmetic, compared with the true
Taylor coefficients O_mn of Omega = I log(1-u) + (1-I) log(1-I), u = (x+y-xy)/2, I = xy(1+(1-x)(1-y))."""
from fractions import Fraction as Fr
from math import comb, ceil
import sys
Dim = 27
N = Dim + 3  # truncation: keep exponents 0..N-1 in each variable

def nck(n, k):  # Matlab nchoosek errors on k<0 or k>n; frankl7.m loops never hit those (asserted)
    assert 0 <= k <= n, (n, k)
    return comb(n, k)

# --- frankl7.m, 1-based arrays as dicts ---
A = {}; B = {}; C = {}; D = {}
for m in range(1, Dim + 1):
    for n in range(1, Dim + 1):
        for k in range(max(m, n), m + n + 1):
            A[k, m, n] = (-1) ** (m + n - k) * nck(k, k - n) * nck(n, k - m)
for m in range(1, Dim + 1):
    for n in range(1, Dim + 1):
        for k in range(ceil(max(m, n) / 2), min(m, n) + 1):
            for d in range(max(m + n - 3 * k, 0), min(m, n) - k + 1):
                B[k, m, n] = B.get((k, m, n), 0) + (-1) ** (m + n) * nck(k, d + 3 * k - m - n) \
                    * nck(-2 * k - d + m + n, m - k - d) * nck(n - k, d)
for m in range(1, Dim + 1):
    for n in range(1, Dim + 1):
        C[m, n] = sum(-Fr(A[k, m, n], k * 2 ** k) for k in range(max(m, n), m + n + 1))
        D[m, n] = sum(-Fr(B.get((k, m, n), 0), k) for k in range(ceil(max(m, n) / 2), min(m, n) + 1))
O = {(i, j): Fr(0) for i in range(1, Dim + 3) for j in range(1, Dim + 3)}
def add(r0, c0, M, s):  # O(r0:r0+Dim-1, c0:c0+Dim-1) += s*M
    for m in range(1, Dim + 1):
        for n in range(1, Dim + 1):
            O[r0 + m - 1, c0 + n - 1] += s * M[m, n]
add(2, 2, C, 2); add(3, 2, C, -1); add(2, 3, C, -1); add(3, 3, C, 1)
add(1, 1, D, 1); add(2, 2, D, -2); add(3, 2, D, 1); add(2, 3, D, 1); add(3, 3, D, -1)
# Matlab O(i,j) with the stated assembly is the coefficient of x^i y^j (shift by xy moves (m,n)->(m+1,n+1))

# --- true coefficients by truncated power series ---
def mul(P, Q):
    R = [[Fr(0)] * N for _ in range(N)]
    for a in range(N):
        for b in range(N):
            p = P[a][b]
            if p:
                for c in range(N - a):
                    Qc = Q[c]
                    for d in range(N - b):
                        if Qc[d]:
                            R[a + c][b + d] += p * Qc[d]
    return R
def zero(): return [[Fr(0)] * N for _ in range(N)]
def poly(terms):
    P = zero()
    for (a, b), v in terms.items(): P[a][b] += v
    return P
def add_(P, Q, s=1):
    return [[P[a][b] + s * Q[a][b] for b in range(N)] for a in range(N)]
def log1m(P):  # log(1-P) = -sum P^k/k, P without constant term
    R = zero(); Pk = P
    for k in range(1, 2 * N):
        if all(v == 0 for row in Pk for v in row): break
        R = add_(R, Pk, Fr(-1, k)); Pk = mul(Pk, P)
    return R
I = poly({(1, 1): 2, (2, 1): -1, (1, 2): -1, (2, 2): 1})
u = poly({(1, 0): Fr(1, 2), (0, 1): Fr(1, 2), (1, 1): Fr(-1, 2)})
Lu, LI = log1m(u), log1m(I)
one = poly({(0, 0): 1})
Om = add_(mul(I, Lu), mul(add_(one, I, -1), LI))

idx = range(3, Dim + 1)
diff = sum(1 for i in idx for j in idx if O[i, j] != Om[i][j])
print("frankl7.m block O(3:Dim,3:Dim), Dim=27: size", len(idx), "x", len(idx))
print("entries differing from true [O_mn]_{3<=m,n<=27}:", diff, "/", len(idx) ** 2)
# (80) check: D is the coefficient array of log(1 - f(x)f(y)), not of log(1-I)
ff = poly({(1, 1): 1, (2, 1): -1, (1, 2): -1, (2, 2): 1})
Lff = log1m(ff)
print("D == [x^m y^n] log(1 - f(x)f(y)), 1<=m,n<=27:", all(D[m, n] == Lff[m][n] for m in range(1, Dim + 1) for n in range(1, Dim + 1)))
print("D == [x^m y^n] log(1 - I),        1<=m,n<=27:", all(D[m, n] == LI[m][n] for m in range(1, Dim + 1) for n in range(1, Dim + 1)))
print("C == [x^m y^n] log(1 - u),        1<=m,n<=27:", all(C[m, n] == Lu[m][n] for m in range(1, Dim + 1) for n in range(1, Dim + 1)))
def pd(M):
    M = [row[:] for row in M]; n = len(M)
    for k in range(n):
        if M[k][k] <= 0: return False
        for i in range(k + 1, n):
            f = M[i][k] / M[k][k]
            for j in range(k, n): M[i][j] -= f * M[k][j]
    return True
L = list(idx)
print("frankl7.m block positive definite (exact LDL^T):", pd([[O[i, j] for j in L] for i in L]))
print("true [O_mn]_{3..27} positive definite (exact LDL^T):", pd([[Om[i][j] for j in L] for i in L]))
print("true O_22, O_33, O_34, O_44:", Om[2][2], Om[3][3], Om[3][4], Om[4][4])
