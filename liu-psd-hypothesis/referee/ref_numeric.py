"""Referee numerical/adversarial tests (floating point; high precision mpmath where conditioning requires it).
Tests the FINAL inequality directly on Liu's kernel, not through the report's decomposition:
      L(mu) := -sum_ij c_i c_j h(I(x_i,x_j))  >=  0.49 * R(mu),   R(mu) := sum_{k>=3} M_k^2/(k(k-1))
for atomic signed measures mu = sum c_i delta_{x_i} with M_1 = M_2 = 0.
"""
import sys, random, math
import numpy as np
import mpmath as mp
from fractions import Fraction as Fr
from math import comb

random.seed(20261127)
mp.mp.dps = 120

def h(t):
    if t <= 0 or t >= 1: return mp.mpf(0)
    return -t * mp.log(t) - (1 - t) * mp.log(1 - t)
def Ifun(x, y): return x * y * (1 + (1 - x) * (1 - y))
def G(t):
    if t >= 1: return mp.mpf(1)
    if t <= 0: return mp.mpf(0)
    return (1 - t) * mp.log(1 - t) + t
def Rker(x, y):
    t = x * y
    return G(t) - t * t / 2          # sum_{k>=3} t^k/(k(k-1))

def nullspace(xs, with_M0=False):
    """exact-ish (mp) basis of {c : sum c x = 0, sum c x^2 = 0 [, sum c = 0]}"""
    N = len(xs)
    rows = ([[mp.mpf(1)] * N] if with_M0 else []) + [[x for x in xs], [x * x for x in xs]]
    k = len(rows)
    A = mp.matrix(rows)
    # choose pivot columns = the k largest distinct nodes (well conditioned enough at 120+ digits)
    order = sorted(range(N), key=lambda i: -xs[i])
    pc = order[:k]; fc = [i for i in range(N) if i not in pc]
    Ap = mp.matrix(k, k);
    for a in range(k):
        for b in range(k): Ap[a, b] = A[a, pc[b]]
    P = mp.zeros(N, len(fc))
    for j, f in enumerate(fc):
        rhs = mp.matrix([-A[a, f] for a in range(k)])
        sol = mp.lu_solve(Ap, rhs)
        P[f, j] = 1
        for b in range(k): P[pc[b], j] = sol[b]
    return P

def min_ratio(xs, with_M0=False, want_vec=False):
    xs = [mp.mpf(x) for x in xs]
    N = len(xs)
    K = mp.matrix(N, N); R = mp.matrix(N, N)
    for i in range(N):
        for j in range(i, N):
            K[i, j] = K[j, i] = -h(Ifun(xs[i], xs[j]))
            R[i, j] = R[j, i] = Rker(xs[i], xs[j])
    P = nullspace(xs, with_M0)
    A = P.T * K * P; B = P.T * R * P
    A = (A + A.T) / 2; B = (B + B.T) / 2
    Lc = mp.cholesky(B)
    Li = mp.inverse(Lc)
    Cm = Li * A * Li.T; Cm = (Cm + Cm.T) / 2
    ev = mp.eigsy(Cm, eigvals_only=True)
    lam = min(ev[i] for i in range(len(ev)))
    lamA = min(mp.eigsy(A, eigvals_only=True))
    return lam, lamA

def report(name, xs, **kw):
    try:
        lam, lamA = min_ratio(xs, **kw)
        print(f"  {name:55s} N={len(xs):3d}  min L/R = {mp.nstr(lam, 12):>16s}   min eig of projected kernel = {mp.nstr(lamA, 6)}")
        return lam
    except Exception as e:
        print(f"  {name:55s} N={len(xs):3d}  FAILED ({type(e).__name__}: {e})")
        return None

worst = []
print("== 1. structured node sets (generalised Rayleigh quotient L/R minimised over ALL weights with M1=M2=0) ==")
sets = {
    "uniform grid (0,1]": [mp.mpf(i) / 12 for i in range(1, 13)],
    "Chebyshev nodes on (0,1)": [(1 + mp.cos(mp.pi * (2 * i + 1) / 28)) / 2 for i in range(14)],
    "cluster at 1: 1 - j*1e-3": [1 - mp.mpf(j) / 1000 for j in range(10)],
    "cluster at 1: 1 - j*1e-6": [1 - mp.mpf(j) / 10 ** 6 for j in range(8)],
    "cluster at 1: 1 - 2^-j": [1 - mp.mpf(2) ** (-j) for j in range(1, 14)] + [mp.mpf(1)],
    "cluster at 0: j*1e-3": [mp.mpf(j) / 1000 for j in range(1, 11)],
    "cluster at 0: 2^-j": [mp.mpf(2) ** (-j) for j in range(0, 12)],
    "cluster at 0 and at 1": [mp.mpf(j) / 500 for j in range(1, 7)] + [1 - mp.mpf(j) / 500 for j in range(0, 6)],
    "cluster at 0.69 (Liu's x*)": [mp.mpf('0.69') + mp.mpf(j) / 10 ** 4 for j in range(-5, 5)],
    "cluster at 0.5": [mp.mpf('0.5') + mp.mpf(j) / 10 ** 5 for j in range(-4, 5)],
    "1, 0.999, + spread": [mp.mpf(1), mp.mpf('0.999'), mp.mpf('0.9'), mp.mpf('0.7'), mp.mpf('0.4'), mp.mpf('0.2'), mp.mpf('0.05'), mp.mpf('0.001')],
}
for nm, xs in sets.items():
    lam = report(nm, xs)
    if lam is not None: worst.append((lam, nm))

print("== 2. same, on the smaller subspace M0=M1=M2=0 (Liu's subspace) ==")
for nm in ["uniform grid (0,1]", "cluster at 1: 1 - j*1e-3", "cluster at 0 and at 1"]:
    lam = report(nm + " [+M0=0]", sets[nm], with_M0=True)

print("== 3. random node sets ==")
mp.mp.dps = 100
lo = None
for t in range(60):
    N = random.randint(4, 11)
    mode = t % 4
    if mode == 0: xs = [random.random() for _ in range(N)]
    elif mode == 1: xs = [1 - random.random() ** 4 for _ in range(N)]      # pushed to 1
    elif mode == 2: xs = [random.random() ** 4 for _ in range(N)]          # pushed to 0
    else: xs = [random.choice([0.0, 0.3, 0.7, 1.0]) + 0.01 * random.random() * random.choice([1, -1]) for _ in range(N)]
    xs = sorted(set(min(1.0, max(1e-6, round(x, 9))) for x in xs))
    if len(xs) < 4: continue
    try:
        lam, _ = min_ratio([mp.mpf(repr(x)) for x in xs])
    except Exception as e:
        print("   skip", type(e).__name__); continue
    if lo is None or lam < lo[0]: lo = (lam, xs)
print(f"  60 random node sets: smallest min L/R = {mp.nstr(lo[0], 12)} at nodes {['%.4f' % x for x in lo[1]]}")
worst.append((lo[0], "random"))

print("== 4. optimisation over node positions (Nelder-Mead, several starts) ==")
from scipy.optimize import minimize
mp.mp.dps = 60
def obj(theta):
    xs = sorted(set(round(min(1.0, max(1e-4, abs(math.sin(t)) )), 10) for t in theta))   # maps R -> (0,1]
    if len(xs) < 3: return 10.0
    # keep nodes separated a little so that the mp linear algebra stays meaningful
    for a, b in zip(xs, xs[1:]):
        if b - a < 1e-5: return 10.0
    try:
        lam, _ = min_ratio([mp.mpf(repr(x)) for x in xs])
        return float(lam)
    except Exception:
        return 10.0
best = (10.0, None)
for N in (3, 4, 5, 6):
    for s in range(4):
        th0 = np.array([random.uniform(0.05, 1.5) for _ in range(N)])
        res = minimize(obj, th0, method="Nelder-Mead", options={"maxfev": 220, "xatol": 1e-6, "fatol": 1e-10})
        xs = sorted(abs(math.sin(t)) for t in res.x)
        if res.fun < best[0]: best = (res.fun, xs)
    print(f"  N={N}: best min L/R so far = {best[0]:.10f} at nodes {['%.5f' % x for x in best[1]]}")
worst.append((mp.mpf(best[0]), "optimised"))

print("== 5. 3-atom scan (measure unique up to scale), fine grid ==")
mp.mp.dps = 40
m3 = (mp.mpf(10), None)
grid = [i / 25 for i in range(1, 26)]
for ia in range(len(grid)):
    for ib in range(ia + 1, len(grid)):
        for ic in range(ib + 1, len(grid)):
            a, b, c = (mp.mpf(repr(grid[ia])), mp.mpf(repr(grid[ib])), mp.mpf(repr(grid[ic])))
            # weights: c ~ cross product of (a,b,c) and (a^2,b^2,c^2)
            w = [b * c * c - c * b * b, c * a * a - a * c * c, a * b * b - b * a * a]
            xs = [a, b, c]
            Lv = -sum(w[i] * w[j] * h(Ifun(xs[i], xs[j])) for i in range(3) for j in range(3))
            Rv = sum(w[i] * w[j] * Rker(xs[i], xs[j]) for i in range(3) for j in range(3))
            q = Lv / Rv
            if q < m3[0]: m3 = (q, (grid[ia], grid[ib], grid[ic]))
print(f"  min L/R over 2300 three-atom measures = {mp.nstr(m3[0], 12)} at {m3[1]}")
worst.append((m3[0], "3-atom"))

print("== 6. spectrum of 1+X (X_mn = W_mn sqrt(m(m+1)n(n+1)), m,n>=2): finite sections ==")
def Wex(m, n):
    return sum((Fr((-1) ** i * comb(m, i) * comb(n - i + m - 2, n - i), 2 ** (n - i + m - 1)) for i in range(min(m, n) + 1)), Fr(0)) / (m * (m - 1))
NN = 130
Wf = np.array([[float(Wex(m, n)) for n in range(2, NN)] for m in range(2, NN)])
d = np.array([math.sqrt(m * (m + 1)) for m in range(2, NN)])
X = Wf * np.outer(d, d)
for n_ in (10, 38, 80, NN - 2):
    ev = np.linalg.eigvalsh(np.eye(n_) + X[:n_, :n_])
    print(f"  section size {n_:3d}: lambda_min(1+X) = {ev[0]:.9f}, lambda_max = {ev[-1]:.6f}")
print("  true Hilbert-Schmidt sums:  ||X_HT||^2 (H=2..39, T=40..129) =", float((X[:38, 38:] ** 2).sum()), "  ||X_TT||^2 =", float((X[38:, 38:] ** 2).sum()))
print("  max_{m,n<130} |W_mn| (7/5)^(m+n) / M =", max(abs(Wf[i, j]) * 1.4 ** (i + j + 4) for i in range(NN - 2) for j in range(NN - 2)) / (7092 / 175))

print("== 7. sup of |F| on the torus |a|=|b|=7/5 and holomorphy domain ==")
th = np.linspace(0, 2 * np.pi, 1201)
a = 1.4 * np.exp(1j * th)[:, None]; b = 1.4 * np.exp(1j * th)[None, :]
q = (1 - a) * (1 - b)
F = (1 + q) * np.log(1 + q) - q
print("  max |F| on 1201x1201 grid =", np.abs(F).max(), " (claimed bound M = 7092/175 =", 7092 / 175, ")")
print("  min distance of 1+q from the cut (-inf,0] on the torus: min over grid of |Im|+max(Re,0) =",
      float(np.min(np.where((1 + q).real <= 0, np.abs((1 + q).imag), 10.0))))
for rr in (1.40, 1.41, 1.4142, 1.42, 1.45):
    a = rr * np.exp(1j * th)[:, None]; b = rr * np.exp(1j * th)[None, :]; z = 1 + (1 - a) * (1 - b)
    print(f"  r={rr}: min |Im(1+q)| over grid points with Re(1+q) <= 0 : {float(np.min(np.where(z.real <= 0, np.abs(z.imag), 10.0))):.5f}")

print("== summary: smallest L/R seen anywhere ==")
for lam, nm in sorted(worst, key=lambda t: t[0])[:5]:
    print(f"  {mp.nstr(lam, 12)}  ({nm})")
print("  claimed lower bound: 0.49")
