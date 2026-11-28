"""Exact checks of every number stated in liu-psd.tex that is not already
produced by liu-psd-hypothesis/verify/exact_checks.py.

Standard library only.  Run:  python3 -I check_paper_numbers.py
Floating point is used only where the output is labelled 'float'.
"""
from fractions import Fraction as Fr
from math import comb, log
import cmath

H = 40          # head = indices 2..39 (38 indices)
NMAX = 90       # range for the coefficient checks

# --- W via the one-variable recursion (Lean's tc) ---------------------------
# tc[k][n] = [b^n] (1-b)^(k+1) (2-b)^(-k);  (2-b) tc[k+1] = (1-b) tc[k]
def tc_table(K, N):
    t = [[Fr(0)] * (N + 1) for _ in range(K + 1)]
    t[0][0], t[0][1] = Fr(1), Fr(-1)
    for k in range(K):
        for n in range(N + 1):
            prev = t[k + 1][n - 1] if n else Fr(0)
            rhs = t[k][n] - (t[k][n - 1] if n else Fr(0))
            t[k + 1][n] = (rhs + prev) / 2
    return t

T = tc_table(NMAX, NMAX)
def W(m, n):  # m >= 2
    return T[m - 1][n] / (m * (m - 1))

# closed formula (REPORT Step 3)
def W_closed(m, n):
    s = Fr(0)
    for i in range(0, min(m, n) + 1):
        s += Fr((-1) ** i * comb(m, i) * comb(n - i + m - 2, n - i), 2 ** (n - i + m - 1))
    return s / (m * (m - 1))

ok = all(W(m, n) == W_closed(m, n) for m in range(2, 45) for n in range(0, 45))
print("W(recursion) == closed formula, 2<=m<45, 0<=n<45:", ok)
print("symmetric 2<=m,n<60:", all(W(m, n) == W(n, m) for m in range(2, 60) for n in range(2, 60)))
print("W22, W23, W33 =", W(2, 2), W(2, 3), W(3, 3))

# decay bound used in the paper: |W_mn| <= 2 kappa^(m-2) theta^(n-2) <= 2 theta^(m+n-4)
kappa, theta = Fr(12, 17), Fr(5, 7)
print("|W_mn| <= 2 kappa^(m-2) theta^(n-2), 2<=m,n<=%d:" % NMAX,
      all(abs(W(m, n)) <= 2 * kappa ** (m - 2) * theta ** (n - 2)
          for m in range(2, NMAX + 1) for n in range(2, NMAX + 1)))
worst = max(abs(W(m, n)) / (theta ** (m + n - 4)) for m in range(2, 61) for n in range(2, 61))
print("max_{2<=m,n<=60} |W_mn| / theta^(m+n-4) = %.6f  (bound used: 2)" % float(worst))

# --- head: exact LDL^T of ((1/2)D + W)_{2<=m,n<40} ----------------------------
idx = list(range(2, H))
A = [[(Fr(1, 2 * m * (m + 1)) if m == n else Fr(0)) + W(m, n) for n in idx] for m in idx]
piv = []
A = [row[:] for row in A]
for k in range(len(idx)):
    p = A[k][k]
    piv.append(p)
    if p <= 0:
        break
    for i in range(k + 1, len(idx)):
        f = A[i][k] / p
        for j in range(k, len(idx)):
            A[i][j] -= f * A[k][j]
print("head: %d pivots, all positive: %s" % (len(piv), all(p > 0 for p in piv)))
scaled = [float(p * m * (m + 1)) for p, m in zip(piv, idx)]
print("head: min pivot*m(m+1) = %.6f (float)" % min(scaled))

# --- tail constants --------------------------------------------------------
x0 = theta ** 2   # 25/49
def S(K):
    return x0 ** K * (Fr(K * (K + 1)) / (1 - x0) + 2 * (K + 1) * x0 / (1 - x0) ** 2
                      + 2 * x0 ** 2 / (1 - x0) ** 3)
print("S(K)-S(K+1) == K(K+1)x0^K for K<100:",
      all(S(K) - S(K + 1) == K * (K + 1) * x0 ** K for K in range(100)))
C = 4 / theta ** 8          # (2 theta^-4)^2
e1 = C * S(2) * S(H)
e2 = C * S(H) ** 2
print("eps1^2 <= 4 theta^-8 S(2) S(40) = %.4e ; <= 1/10^4: %s" % (float(e1), e1 <= Fr(1, 10 ** 4)))
print("eps2^2 <= 4 theta^-8 S(40)^2   = %.4e ; <= 1/10^4: %s" % (float(e2), e2 <= Fr(1, 10 ** 4)))
print("theta^-4 =", 1 / theta ** 4, " S(2) =", float(S(2)), " S(40) = %.4e" % float(S(H)))
# a hand-checkable bound: S(40) <= 2*1640*x0^40/(1-x0)^3 ?
print("S(40) <= 41*42*x0^40/(1-x0)^3:", S(H) <= 41 * 42 * x0 ** 40 / (1 - x0) ** 3)
print("S(2)  <= 6/(1-x0)^3:", S(2) <= 6 / (1 - x0) ** 3, float(6 / (1 - x0) ** 3))

# --- Theorem 2 caveat: the point t0 with I(t,t) = 1 --------------------------
# t^4 - 2t^3 + 2t^2 - 1 = (t-1)(t^3 - t^2 + t + 1)
lo, hi = Fr(-1), Fr(0)
g = lambda t: t ** 3 - t ** 2 + t + 1
for _ in range(60):
    mid = (lo + hi) / 2
    if g(mid) < 0:
        lo = mid
    else:
        hi = mid
print("real root t0 of t^3-t^2+t+1 in (%.10f, %.10f) (float display)" % (float(lo), float(hi)))
print("g(-0.55) < 0 < g(-0.54):", g(Fr(-55, 100)) < 0 < g(Fr(-54, 100)))
print("cubic discriminant (negative => one real root):",
      18 * 1 * (-1) * 1 * 1 - 4 * (-1) ** 3 * 1 + (-1) ** 2 * 1 ** 2 - 4 * 1 * 1 ** 3 - 27 * 1 ** 2 * 1 ** 2)
# I(t,t) on (t0,0]: I = t^2 (1+(1-t)^2) increasing as t decreases from 0? check monotone on [-0.55,0]
I = lambda t: t * t * (1 + (1 - t) ** 2)
print("I(t,t) strictly decreasing on [-0.55,0] (grid of 1100):",
      all(I(Fr(-k, 2000)) < I(Fr(-k - 1, 2000)) for k in range(1100)))
print("dI/dt at t0 (float):", float(2 * lo * (1 + (1 - lo) ** 2) - 2 * lo * lo * (1 - lo)))

# --- Remarks on Liu: indefiniteness on {M0 = 0} (float) ---------------------
def h(t):
    return 0.0 if t <= 0 or t >= 1 else -t * log(t) - (1 - t) * log(1 - t)
def Pi(x, y, l=1.0):   # x = 1-s; f(x) = l x (1-x)
    return x * y + (l * x * (1 - x)) * (l * y * (1 - y))
def Phi_delta(a, b, l=1.0):  # int int h(Pi) d delta d delta, delta = delta_a - delta_b (x-coords)
    return h(Pi(a, a, l)) + h(Pi(b, b, l)) - 2 * h(Pi(a, b, l))
for (a, b) in [(0.7, 0.1), (0.5, 0.0), (0.9, 0.3)]:
    print("float: -intint h(I) d delta d delta for delta_x=%.1f - delta_x=%.1f: %.5f" % (a, b, -Phi_delta(a, b)))
print("float: l -> 0 limit, delta_0.7 - delta_0.1: intint h(xy) = %.5f" % Phi_delta(0.7, 0.1, 0.0))
for l in [0.0, 0.25, 0.5, 0.75, 1.0]:
    print("   l=%.2f: intint h(Pi_l) d delta d delta = %.5f" % (l, Phi_delta(0.7, 0.1, l)))

# --- Liu's (80) at (m,n) = (1,1), and against log(1 - x y xbar ybar) ---------
def liu80(m, n):
    s = Fr(0)
    for k in range(-(-max(m, n) // 2), min(m, n) + 1):
        if k <= 0:
            continue
        inner = 0
        for d in range(max(m + n - 3 * k, 0), min(m, n) - k + 1):
            a = d + 3 * k - m - n
            inner += (comb(k, a) if 0 <= a <= k else 0) * comb(m + n - d - 2 * k, m - k - d) * comb(n - k, d)
        s += Fr(inner, k)
    return (-1) ** (m + n + 1) * s

def series_log1m(P, N):  # coefficients of log(1 - P) up to total degree N in each var; P dict
    # log(1-P) = -sum P^k/k ; P has no constant term
    from collections import defaultdict
    res = defaultdict(Fr)
    powk = {(0, 0): Fr(1)}
    for k in range(1, 2 * N + 1):
        new = defaultdict(Fr)
        for (i, j), c in powk.items():
            for (p, q), e in P.items():
                if i + p <= N and j + q <= N:
                    new[(i + p, j + q)] += c * e
        powk = {key: v for key, v in new.items() if v != 0}
        if not powk:
            break
        for key, v in powk.items():
            res[key] -= v / k
    return res

N = 15
# I = xy(1 + (1-x)(1-y)) = 2xy - x^2 y - x y^2 + x^2 y^2
P_I = {(1, 1): Fr(2), (2, 1): Fr(-1), (1, 2): Fr(-1), (2, 2): Fr(1)}
# J = xy(1-x)(1-y) = xy - x^2 y - x y^2 + x^2 y^2
P_J = {(1, 1): Fr(1), (2, 1): Fr(-1), (1, 2): Fr(-1), (2, 2): Fr(1)}
LI = series_log1m(P_I, N)
LJ = series_log1m(P_J, N)
print("[xy] log(1-I) =", LI[(1, 1)], "; Liu (80) at (1,1) =", liu80(1, 1))
print("(80) == [x^m y^n] log(1 - x y xbar ybar) for 1<=m,n<=%d:" % N,
      all(liu80(m, n) == LJ[(m, n)] for m in range(1, N + 1) for n in range(1, N + 1)))
print("(80) == [x^m y^n] log(1 - I): number of mismatches for 1<=m,n<=%d:" % N,
      sum(liu80(m, n) != LI[(m, n)] for m in range(1, N + 1) for n in range(1, N + 1)))
