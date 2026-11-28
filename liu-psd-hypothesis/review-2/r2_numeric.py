#!/usr/bin/env python3
"""Review-2 adversarial numerics (mpmath + numpy/scipy).  Sanity checks only; no proof rests on them.

Run:  <python with mpmath, numpy, scipy> -I r2_numeric.py [seconds_budget]

A. For signed measures  mu = sum c_i delta_{x_i}  with M1 = M2 = 0 we compute the smallest
   generalized eigenvalue  lam = min  (-sum c_i c_j h(I(x_i,x_j))) / (sum_{k>=3} M_k^2/(k(k-1)))
   using the closed form  sum_{k>=3} t^k/(k(k-1)) = G(t) - t^2/2,  G(t) = (1-t)log(1-t) + t,
   at 100 digits, and minimize lam over node positions (Nelder-Mead from random starts).
   Theorem A asserts lam >= 49/100 for every node set.
B. Liu's own test: min eigenvalue of [-h(Pi_{s,t}(0,0))] on {M0 = M1 = M2 = 0} on grids, 60 digits.
C. The reduction identity  -iint h(I) = sum E_mn M_{m+1} M_{n+1} + Gamma  on random measures
   supported in [0, 0.9] (all series then converge geometrically).
D. The Theorem 12 gap: Phi(delta,delta) values and a finite-difference second derivative of J.
"""
import sys, time, random
import mpmath as mp
import numpy as np
from scipy.optimize import minimize

budget = float(sys.argv[1]) if len(sys.argv) > 1 else 600.0
mp.mp.dps = 100


def h(t):
    t = mp.mpf(t)
    if t <= 0 or t >= 1:
        return mp.mpf(0)
    return -t * mp.log(t) - (1 - t) * mp.log(1 - t)


def I(x, y):
    return x * y * (1 + (1 - x) * (1 - y))


def Gt(t):
    t = mp.mpf(t)
    if t >= 1:
        return mp.mpf(1)
    return (1 - t) * mp.log(1 - t) + t


def nullbasis(xs, k0):
    """orthonormal basis of {c : sum c x^k = 0, k0 <= k <= 2}"""
    n = len(xs)
    A = mp.matrix([[mp.mpf(x) ** k for x in xs] for k in range(k0, 3)])
    # QR of A^T, take complement
    Q, R = mp.qr(A.T, mode='full')
    return Q[:, A.rows:n]


def lam_min(xs, k0=1):
    xs = [mp.mpf(x) for x in xs]
    n = len(xs)
    K = mp.matrix(n, n)
    Nm = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            K[i, j] = -h(I(xs[i], xs[j]))
            t = xs[i] * xs[j]
            Nm[i, j] = Gt(t) - t * t / 2
    Z = nullbasis(xs, k0)
    Kz = Z.T * K * Z
    Nz = Z.T * Nm * Z
    Nz = (Nz + Nz.T) / 2
    Kz = (Kz + Kz.T) / 2
    L = mp.cholesky(Nz)
    Li = mp.inverse(L)
    Mx = Li * Kz * Li.T
    Mx = (Mx + Mx.T) / 2
    ev = mp.eigsy(Mx, eigvals_only=True)
    return min(ev)


def nodes(z):
    # map R^n -> distinct nodes in (0,1]
    return sorted(1 / (1 + mp.e ** (-mp.mpf(float(v)))) for v in z)


print('A. adversarial minimization of lam (Theorem A asserts lam >= 0.49)')
random.seed(12345)
best = (mp.inf, None)
t0 = time.time()
starts = 0
for n in (4, 5, 6, 7, 8, 9, 10):
    for rep in range(6):
        if time.time() - t0 > budget * 0.8:
            break
        starts += 1
        if rep % 3 == 0:
            z0 = np.array([random.gauss(2.5, 1.5) for _ in range(n)])   # near x = 1
        elif rep % 3 == 1:
            z0 = np.array([random.gauss(-2.0, 1.5) for _ in range(n)])  # near x = 0
        else:
            z0 = np.array([random.gauss(0.8, 0.6) for _ in range(n)])   # near Liu's x* ~ 0.69
        def obj(z):
            xs = nodes(z)
            if min(b - a for a, b in zip(xs, xs[1:])) < mp.mpf(10) ** -6:
                return 1e3
            try:
                return float(lam_min(xs))
            except Exception:
                return 1e3
        r = minimize(obj, z0, method='Nelder-Mead', options={'maxfev': 250, 'xatol': 1e-6, 'fatol': 1e-9})
        xs = nodes(r.x)
        v = lam_min(xs)
        if v < best[0]:
            best = (v, [float(x) for x in xs])
        print('   n=%d start=%d  lam=%s  nodes=%s' % (n, rep, mp.nstr(v, 8), [round(float(x), 6) for x in xs]))
        sys.stdout.flush()
print('   starts:', starts, ' best lam =', mp.nstr(best[0], 10), 'at', best[1])

print('B. Liu-type test: min eigenvalue of [-h(Pi)] on {M0=M1=M2=0} (x-grid)')
mp.mp.dps = 60
for n in (12, 20, 30):
    xs = [mp.mpf(i) / (n - 1) for i in range(n)]               # uniform, includes 0 and 1
    K = mp.matrix(n, n)
    for i in range(n):
        for j in range(n):
            K[i, j] = -h(I(xs[i], xs[j]))
    Z = nullbasis(xs, 0)
    ev = mp.eigsy((Z.T * K * Z + (Z.T * K * Z).T) / 2, eigvals_only=True)
    print('   uniform grid n=%d: min eig = %s, max eig = %s' % (n, mp.nstr(min(ev), 6), mp.nstr(max(ev), 6)))
    # without the M2 constraint (only mass and first moment): should be indefinite
    Z1 = nullbasis(xs, 0)[:, :]
    A = mp.matrix([[mp.mpf(x) ** k for x in xs] for k in range(0, 2)])
    Q, R = mp.qr(A.T, mode='full')
    Z2 = Q[:, 2:n]
    ev2 = mp.eigsy((Z2.T * K * Z2 + (Z2.T * K * Z2).T) / 2, eigvals_only=True)
    print('      only M0=M1=0: min eig = %s (negative => form indefinite there; Liu: signature <= 1)'
          % mp.nstr(min(ev2), 6), ' #neg =', sum(1 for e in ev2 if e < -mp.mpf(10) ** -40))

print('C. reduction identity on random measures in [0,0.9]')
mp.mp.dps = 40


def W(m, n):
    s = mp.mpf(0)
    for i in range(0, min(m, n) + 1):
        s += (-1) ** i * mp.binomial(m, i) * mp.binomial(n - i + m - 2, n - i) / mp.mpf(2) ** (n - i + m - 1)
    return s / (m * (m - 1))


Wc = {(m, n): W(m, n) for m in range(2, 90) for n in range(2, 90)}
for trial in range(3):
    random.seed(trial)
    xs = [mp.mpf(random.uniform(0.05, 0.9)) for _ in range(6)]
    # c with M1 = M2 = 0 (M0 free)
    A = mp.matrix([[x ** k for x in xs] for k in (1, 2)])
    Q, R = mp.qr(A.T, mode='full')
    c = Q[:, 2] + mp.mpf('0.37') * Q[:, 3] - mp.mpf('1.3') * Q[:, 4]
    lhs = -mp.fsum(c[i] * c[j] * h(I(xs[i], xs[j])) for i in range(6) for j in range(6))
    M = lambda k: mp.fsum(c[i] * xs[i] ** k for i in range(6))
    Ms = {k: M(k) for k in range(0, 200)}
    Epart = mp.fsum((Wc[(m, n)] + (mp.mpf(1) / (m * (m + 1)) if m == n else 0)) * Ms[m + 1] * Ms[n + 1]
                    for m in range(2, 90) for n in range(2, 90))
    Gam = mp.fsum(mp.binomial(k, i) / (k * (k - 1)) * mp.fsum(c[j] * xs[j] ** k * (1 - xs[j]) ** i for j in range(6)) ** 2
                  for k in range(2, 120) for i in range(1, k + 1))
    rhs_norm = mp.fsum(Ms[k] ** 2 / (k * (k - 1)) for k in range(3, 199))
    print('   trial %d: lhs=%s  E+Gamma=%s  diff=%s  lhs/sum M_k^2/(k(k-1)) = %s'
          % (trial, mp.nstr(lhs, 15), mp.nstr(Epart + Gam, 15), mp.nstr(lhs - Epart - Gam, 3), mp.nstr(lhs / rhs_norm, 8)))

print('D. Theorem 12 gap')
mp.mp.dps = 30
hh = lambda t: h(t)
Ix = lambda x, y, l=1: x * y + (l * x * (1 - x)) * (l * y * (1 - y))
Phi_dd = lambda a, b, l=1: hh(Ix(a, a, l)) + hh(Ix(b, b, l)) - 2 * hh(Ix(a, b, l))
print('   Phi(d,d), d = delta_0.7 - delta_0.1:', mp.nstr(Phi_dd(0.7, 0.1), 6),
      '; d = delta_0.5 - delta_0:', mp.nstr(Phi_dd(0.5, 0.0), 6),
      '; l -> 0 limit:', mp.nstr(hh(0.49) + hh(0.01) - 2 * hh(0.07), 6))
print('   Phi(d,d) for l in (0,1]:', [mp.nstr(Phi_dd(0.7, 0.1, l), 5) for l in (1e-6, 0.25, 0.5, 0.75, 1.0)])


def J(P0, P1, q, beta):
    # P = list of (x, w) in the variable x = 1 - s ; Psi uses h(s̄ t̄) = h(x y); linear term h(S) = h(1-x) = h(x)
    mix = [(x, (1 - q) * w) for x, w in P0] + [(x, q * w) for x, w in P1]
    Psi = mp.fsum(w1 * w2 * hh(x1 * x2) for x1, w1 in mix for x2, w2 in mix)
    Phi = lambda P: mp.fsum(w1 * w2 * hh(Ix(x1, x2)) for x1, w1 in P for x2, w2 in P)
    lin = mp.fsum(w * hh(x) for x, w in mix)
    return (1 - beta) * Psi + beta * ((1 - q) * Phi(P0) + q * Phi(P1)) - lin


eta = mp.mpf('0.1')
for q in (mp.mpf('0.3'), mp.mpf('0.5'), mp.mpf('0.9')):
    beta = mp.mpf('0.1')
    def path(tau):
        P0 = [(1, 1 - 2 * eta), (mp.mpf('0.7'), eta + tau), (mp.mpf('0.1'), eta - tau)]
        r = (1 - q) / q
        P1 = [(1, 1 - 2 * eta), (mp.mpf('0.7'), eta - r * tau), (mp.mpf('0.1'), eta + r * tau)]
        return J(P0, P1, q, beta)
    d = mp.mpf('1e-4')
    sec = (path(d) - 2 * path(0) + path(-d)) / d ** 2
    pred = 2 * beta * (1 - q) / q * Phi_dd(0.7, 0.1)
    print('   q=%s beta=0.1: J\'\'(0) finite diff = %s, predicted 2*beta*qbar/q*Phi(d,d) = %s'
          % (q, mp.nstr(sec, 8), mp.nstr(pred, 8)))
