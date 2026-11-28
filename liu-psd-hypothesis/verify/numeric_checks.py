"""High-precision adversarial tests (mpmath).  Imports nothing from ../liu, ../referee or ../../lean.

Run:  PY -I numeric_checks.py      (PY = a Python with mpmath)

 1  bottom of the spectrum of 1+X = D^{-1/2}(D+W)D^{-1/2} on sections 2<=m,n<N, N = 40, 80, 160;
    Rayleigh quotients of D+W for random vectors supported on [K, K+30], K = 40, 100, 200 (directions at large indices).
 2  the measure form itself:  min over weights c with sum c = sum c x = sum c x^2 = 0 of
        L(c) / R(c),  L = -sum_ij c_i c_j h(I(x_i,x_j)),  R = sum_{k>=3} M_k^2/(k(k-1)),
    and min eigenvalue of L on that subspace (orthonormal basis), for adversarial node sets.
 3  end-to-end identity  L = sum_{m>=2} D_m M_{m+1}^2 + sum_{m,n>=2} W_mn M_{m+1}M_{n+1} + Gram,  atoms at 0 and 1 included.
 4  Liu's Theorem 12 issue: the form on the larger space {sum c = 0} only (what the proof of Thm 12 would need for 0<q<1).
"""
import random
from mpmath import mp, mpf, log, matrix, eigsy, inverse, sqrt

mp.dps = 80
random.seed(20261127)

def h(t):
    t = mpf(t)
    if t <= 0 or t >= 1:
        return mpf(0)
    return -t * log(t) - (1 - t) * log(1 - t)

def I(x, y):
    return x * y * (1 + (1 - x) * (1 - y))

# ---------- W by the recursion (exact rationals converted to mp)
from fractions import Fraction as Fr
def t_table(M, N):
    t = {1: [Fr(1), Fr(-1)] + [Fr(0)] * (N - 1)}
    for m in range(1, M):
        prev, s = t[m], []
        for n in range(N + 1):
            s.append(((s[n - 1] if n else 0) + prev[n] - (prev[n - 1] if n else 0)) / 2)
        t[m + 1] = s
    return t
NMAX = 240
TT = t_table(NMAX + 1, NMAX + 1)
def W(m, n):
    return mpf(TT[m][n].numerator) / TT[m][n].denominator / (m * (m - 1))
def D(m):
    return mpf(1) / (m * (m + 1))

print("1  spectrum of 1+X")
mp.dps = 40
for N in (40, 80, 160):
    n = N - 2
    A = matrix(n, n)
    for i in range(n):
        for j in range(n):
            m1, m2 = i + 2, j + 2
            A[i, j] = (1 if i == j else 0) + W(m1, m2) * sqrt(m1 * (m1 + 1) * m2 * (m2 + 1))
    ev = eigsy(A, eigvals_only=True)
    print("   N=%d: min eig %s, max eig %s" % (N, mp.nstr(min(ev), 12), mp.nstr(max(ev), 12)))
for K in (40, 100, 200):
    worst = mpf(10)
    for trial in range(200):
        v = {m: mpf(random.gauss(0, 1)) * (1 if trial % 2 else (-1) ** m) for m in range(K, K + 31)}
        num = sum(D(m) * v[m] ** 2 for m in v) + sum(W(a, b) * v[a] * v[b] for a in v for b in v)
        den = sum(D(m) * v[m] ** 2 for m in v)
        worst = min(worst, num / den)
    print("   K=%d: min Rayleigh quotient of D+W relative to D over 200 vectors on [K,K+30]: %s" % (K, mp.nstr(worst, 15)))

print("2  measure form, min L/R and min eig of L on {sum c = sum cx = sum cx^2 = 0}")
mp.dps = 200
def null_basis(xs):
    # orthonormal basis of {c : sum c = sum c x = sum c x^2 = 0} by Gram-Schmidt in R^N
    N = len(xs)
    cons = [[mpf(1)] * N, list(xs), [x * x for x in xs]]
    basis = []
    def proj_out(v, vecs):
        for u in vecs:
            d = sum(a * b for a, b in zip(v, u))
            v = [a - d * b for a, b in zip(v, u)]
        return v
    cons_on = []
    for c in cons:
        c = proj_out(c, cons_on)
        nr = sqrt(sum(a * a for a in c))
        cons_on.append([a / nr for a in c])
    for i in range(N):
        e = [mpf(1) if j == i else mpf(0) for j in range(N)]
        e = proj_out(proj_out(e, cons_on), basis)
        nr = sqrt(sum(a * a for a in e))
        if nr > mpf(10) ** (-30):
            basis.append([a / nr for a in e])
    return basis
def test(xs):
    xs = [mpf(x) for x in xs]
    Z = null_basis(xs)
    N, r = len(xs), len(Z)
    K = [[-h(I(a, b)) for b in xs] for a in xs]
    # R_ij = sum_{k>=3} (x_i x_j)^k/(k(k-1)) = G(x_i x_j) - (x_i x_j)^2/2 in closed form
    Gc = lambda t: mpf(1) if t == 1 else (1 - t) * log(1 - t) + t
    Rk = [[Gc(a * b) - (a * b) ** 2 / 2 for b in xs] for a in xs]
    Lz, Rz = matrix(r, r), matrix(r, r)
    for p in range(r):
        for q in range(r):
            Lz[p, q] = sum(Z[p][i] * K[i][j] * Z[q][j] for i in range(N) for j in range(N))
            Rz[p, q] = sum(Z[p][i] * Rk[i][j] * Z[q][j] for i in range(N) for j in range(N))
    lmin = min(eigsy(Lz, eigvals_only=True))
    # min L/R on the subspace: whiten R (symmetric eigendecomposition), drop directions with
    # R < 1e-120 * max(R) (there all moments M_k, k>=3, vanish to working precision, so L does too)
    lam, Uv = eigsy(Rz)
    keep = [i for i in range(r) if lam[i] > max(lam) * mpf(10) ** (-120)]
    Wm = matrix(r, len(keep))
    for a, i in enumerate(keep):
        for p in range(r):
            Wm[p, a] = Uv[p, i] / sqrt(lam[i])
    G = Wm.T * Lz * Wm
    gmin = min(eigsy((G + G.T) / 2, eigvals_only=True))
    return lmin, gmin
cases = {
    "uniform 14 nodes": [mpf(i) / 13 for i in range(14)],
    "cluster at 1 (1-2^-j, j=0..11) + 0": [mpf(0)] + [1 - mpf(2) ** (-j) for j in range(12)] + [mpf(1)],
    "cluster at 1 spacing 1e-4": [1 - mpf(i) / 10 ** 4 for i in range(10)] + [mpf(0), mpf("0.5")],
    "cluster at 0 spacing 1e-3": [mpf(i) / 10 ** 3 for i in range(10)] + [mpf(1), mpf("0.5")],
    "cluster at 1 (1-2^-j, j=0..15) + 0": [mpf(0)] + [1 - mpf(2) ** (-j) for j in range(16)] + [mpf(1)],
    "cluster at 0.69 + {0,1}": [mpf("0.69") + mpf(i) / 1000 for i in range(-5, 6)] + [mpf(0), mpf(1)],
}
for name, xs in cases.items():
    lmin, gmin = test(xs)
    print("   %-36s min eig L = %s   min L/R = %s" % (name, mp.nstr(lmin, 6), mp.nstr(gmin, 10)))
best = mpf(10)
for trial in range(40):
    xs = sorted(set([mpf(random.random()) for _ in range(random.randint(4, 10))] + [mpf(1)] * (trial % 2)))
    lmin, gmin = test(xs)
    best = min(best, gmin)
    if lmin < 0:
        print("   NEGATIVE eigenvalue found:", xs, lmin)
print("   40 random node sets (4-11 atoms): min L/R = %s" % mp.nstr(best, 10))

print("3  end-to-end identity (finite measure with atoms at 0 and 1)")
mp.dps = 50
xs = [mpf(0), mpf(1), mpf("0.3"), mpf("0.55"), mpf("0.8"), mpf("0.95")]
# choose weights with sum c x = sum c x^2 = 0 (mass free): solve for c_3.. via fixed c_0..c_3
cs = [mpf("0.7"), mpf("-0.4"), mpf("1.1"), mpf("-0.9"), None, None]
a1 = sum(c * x for c, x in zip(cs[:4], xs[:4])); a2 = sum(c * x * x for c, x in zip(cs[:4], xs[:4]))
x4, x5 = xs[4], xs[5]
det = x4 * x5 * x5 - x5 * x4 * x4
cs[4] = (-a1 * x5 * x5 + a2 * x5) / det
cs[5] = (-a2 * x4 + a1 * x4 * x4) / det
Mk = lambda k: sum(c * x ** k for c, x in zip(cs, xs))
print("   M1, M2 =", mp.nstr(Mk(1), 5), mp.nstr(Mk(2), 5))
Lval = -sum(ci * cj * h(I(a, b)) for ci, a in zip(cs, xs) for cj, b in zip(cs, xs))
Kx = 220
v = {m: Mk(m + 1) for m in range(2, Kx)}
Q = sum(D(m) * v[m] ** 2 for m in v) + sum(W(a, b) * v[a] * v[b] for a in v for b in v)
# Gram part = sum_ij c_i c_j [G(I) - G(xy)], computed directly
def G(t):
    t = mpf(t)
    return t if t == 1 else (1 - t) * log(1 - t) + t
gram = sum(ci * cj * (G(I(a, b)) - G(a * b)) for ci, a in zip(cs, xs) for cj, b in zip(cs, xs))
print("   L = %s ; Q*(truncated at m<%d) + Gram = %s ; difference %s"
      % (mp.nstr(Lval, 20), Kx, mp.nstr(Q + gram, 20), mp.nstr(Lval - Q - gram, 5)))
print("   (the difference is the truncation of sum_m D_m M_{m+1}^2, which is O(1/Kx) because of the atom at 1)")

print("4  form on the mass-zero space only (relevant to Liu's Theorem 12)")
for (a, b) in [("0.7", "0.1"), ("0.9", "0.2"), ("0.5", "0.0")]:
    a, b = mpf(a), mpf(b)
    val = -(h(I(a, a)) + h(I(b, b)) - 2 * h(I(a, b)))
    print("   mu = delta_%s - delta_%s (x-coordinates): -int int h(I) dmu dmu = %s" % (mp.nstr(a, 3), mp.nstr(b, 3), mp.nstr(val, 8)))
