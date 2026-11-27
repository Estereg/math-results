"""Referee: independent checks for A402341 (pure Python, exact integers)."""
import sys
from fractions import Fraction as F
from math import comb, factorial

def v2(x):
    x = F(x)
    if x == 0: return None
    a, b = x.numerator, x.denominator
    return (a & -a).bit_length() - 1 - ((b & -b).bit_length() - 1)

# --- a(n) by the power recurrence  k*c_k = sum_{j=1..15} ((n+1)*j - k) * c_{k-j}  for c = coefficients of P^n
def central(n):
    N = 15 * n // 2            # floor; for even n the unique central index
    c = [1]
    for k in range(1, N + 1):
        s = 0
        for j in range(1, min(15, k) + 1):
            s += ((n + 1) * j - k) * c[k - j]
        q, r = divmod(s, k)
        assert r == 0
        c.append(q)
    return c[N]

def naive(n):
    p = [1]
    for _ in range(n):
        q = [0] * (len(p) + 15)
        for i, x in enumerate(p):
            for j in range(16): q[i + j] += x
        p = q
    return max(p), p[15 * n // 2]

if __name__ == '__main__':
    NMAX = int(sys.argv[1])
    # 0. recurrence vs naive vs b-file
    for n in range(0, 40):
        mx, mid = naive(n)
        assert mx == mid == central(n), n
    bf = {int(l.split()[0]): int(l.split()[1]) for l in open('dl/b402341.txt') if l.strip() and l[0] != '#'}
    bad = [n for n in list(range(0, 120)) + [300, 500, 829] if n in bf and central(n) != bf[n]]
    print('b-file terms:', len(bf), 'mismatches vs referee recurrence (n<120, 300, 500, 829):', bad, flush=True)

    # 1. algebra: Q(y) = prod (y^(2^j)+y^(-2^j)) = u^15 (1+2 rho(v)) -- check as Laurent polynomials in y, exactly
    def lmul(a, b):
        r = {}
        for e1, c1 in a.items():
            for e2, c2 in b.items():
                r[e1 + e2] = r.get(e1 + e2, 0) + c1 * c2
        return {e: c for e, c in r.items() if c}
    def lpow(a, k):
        r = {0: 1}
        for _ in range(k): r = lmul(r, a)
        return r
    u = {1: 1, -1: 1}
    Q = {e: 1 for e in range(-15, 16, 2)}
    G = [1]                                   # (1-2v)(1-4v+2v^2)(1-8v+20v^2-16v^3+2v^4)
    for f in ([1, -2], [1, -4, 2], [1, -8, 20, -16, 2]):
        G = [sum(G[i] * f[k - i] for i in range(len(G)) if 0 <= k - i < len(f)) for k in range(len(G) + len(f) - 1)]
    rhs = {}
    for d, cdd in enumerate(G):               # u^15 * sum G_d u^(-2d) = sum G_d u^(15-2d)
        for e, c in lpow(u, 15 - 2 * d).items():
            rhs[e] = rhs.get(e, 0) + cdd * c
    rhs = {e: c for e, c in rhs.items() if c}
    assert rhs == Q, 'step 2 identity fails'
    assert G[0] == 1 and all(x % 2 == 0 for x in G[1:]) and len(G) == 8
    rho = [0] + [x // 2 for x in G[1:]]
    print('step 2 identity OK; G =', G, 'rho =', rho)

    def pmul(a, b):
        r = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b): r[i + j] += x * y
        return r

    # 2. step 3/4 expansion against the definition for several even n (exact rationals)
    for n in (2, 4, 6, 8, 12, 14, 20, 34):
        N = 15 * n // 2
        tot = F(1)
        rp = [1]
        for i in range(1, n + 1):
            rp = pmul(rp, rho)
            for d in range(i, 7 * i + 1):
                num = comb(n, i) * 2 ** i * rp[d]
                for t in range(d): num *= (N - t)
                den = 2 ** d
                for t in range(d): den *= (2 * N - 2 * t - 1)
                tot += F(num, den)
        assert comb(2 * N, N) * tot == central(n), n
        assert v2(tot) == 0
    print('step 3/4 expansion reproduces a(n) for sample even n; bracket is a 2-adic unit there')

    # 3. finite check i<=5 by forward differences (all Delta^k f(0), k=0..deg, must have v2>=1)
    worst = None
    rp = [1]
    for i in range(1, 6):
        rp = pmul(rp, rho)
        for d in range(i, 7 * i + 1):
            def f(m):
                N = 15 * m
                x = comb(2 * m, i) * rp[d]
                for t in range(d): x *= (N - t)
                return F(x * 2 ** i, 2 ** d)
            deg = i + d
            vals = [f(m) for m in range(deg + 2)]
            diffs = []
            row = vals[:]
            for k in range(deg + 2):
                diffs.append(row[0])
                row = [row[j + 1] - row[j] for j in range(len(row) - 1)]
            assert diffs[deg + 1] == 0, 'degree bound wrong'       # confirms deg <= i+d
            for dk in diffs[:deg + 1]:
                w = v2(dk)
                assert w is None or w >= 1, (i, d)
                if w is not None and (worst is None or w < worst[0]): worst = (w, i, d)
            # sanity far beyond the interpolation nodes
            for m in list(range(deg + 2, deg + 60)) + [10 ** 6 + 7, 2 ** 40 + 1, 2 ** 40 + 2, 3 * 2 ** 33]:
                w = v2(f(m))
                assert w is None or w >= 1, (i, d, m)
    print('finite check i<=5 OK (forward differences); min valuation of a difference:', worst)
    # 3b. i>=6 inequality, checked directly for a range: i - d + v2(d!) >= 1 for i<=d<=7i
    for i in range(6, 400):
        for d in range(i, 7 * i + 1):
            assert i - d + v2(factorial(d)) >= 1
    # and it genuinely fails for small i (so the finite check is needed):
    print('i - s2(d) < 1 cases for i<=5:', [(i, d) for i in range(1, 6) for d in range(i, 7 * i + 1) if i - bin(d).count('1') < 1][:12], '...')

    # 4. direct test of the conjecture
    bad = []
    for n in range(0, NMAX + 1, 2):
        if v2(central(n)) != bin(15 * n // 2).count('1'):
            bad.append(n)
        if n % 500 == 0: print('  direct test reached n =', n, flush=True)
    print('direct test, even n <=', NMAX, 'counterexamples:', bad)
