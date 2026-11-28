"""Hostile re-check of the A402341 proof (oeis/REPORT.md, section 2). Pure Python, no imports from the authors.

1. a(n) by repeated convolution with (1+...+x^15), compared with the OEIS b-file (path in argv[1]).
2. The conjecture v2(a(n)) = s2(15n/2) for all even n <= NMAX, using the prefix-sum convolution.
3. Steps 2-3 of the proof: Q(y) = u^15 (1+2 rho(u^-2)) as Laurent polynomials, rho integral,
   and the expansion a(n) = sum C(n,i) 2^i rho^(i)_d C(2N-2d, N-d) for some even n.
4. Step 5: for i <= 5 the Newton forward differences of m -> E(i,d;2m) all have v2 >= 1 and
   the polynomial has degree <= i+d; for 6 <= i <= 2000, s2(d) <= i-1 whenever d <= 7i.
"""
import sys
from fractions import Fraction
from math import comb

NMAX = int(sys.argv[2]) if len(sys.argv) > 2 else 3000


def v2(x):
    if x == 0:
        return 10**9
    if isinstance(x, Fraction):
        return v2(x.numerator) - v2(x.denominator)
    x = abs(x)
    return (x & -x).bit_length() - 1


def s2(n):
    return bin(n).count("1")


# --- 1 and 2: direct computation --------------------------------------------
def step(c):
    # multiply by 1 + x + ... + x^15 using prefix sums
    out = [0] * (len(c) + 15)
    run = 0
    for k in range(len(out)):
        if k < len(c):
            run += c[k]
        if k - 16 >= 0 and k - 16 < len(c):
            run -= c[k - 16]
        out[k] = run
    return out


bfile = {}
if len(sys.argv) > 1:
    for line in open(sys.argv[1]):
        p = line.split()
        if len(p) == 2 and not line.startswith("#"):
            bfile[int(p[0])] = int(p[1])

c = [1]
bad_b = bad_conj = 0
checked_b = 0
for n in range(0, NMAX + 1):
    if n > 0:
        c = step(c)
    a = c[(15 * n) // 2]
    assert a == max(c)
    if n in bfile:
        checked_b += 1
        bad_b += a != bfile[n]
    if n % 2 == 0 and v2(a) != s2(15 * n // 2):
        bad_conj += 1
        print("COUNTEREXAMPLE", n)
print(f"b-file terms compared: {checked_b}, mismatches: {bad_b}")
print(f"conjecture checked for even n <= {NMAX}: failures {bad_conj}")

# --- 3: polynomial identity ---------------------------------------------------
def pmul(a, b):
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] += x * y
    return r


# polynomials in v; 1+2rho = (1-2v)(1-4v+2v^2)(1-8v+20v^2-16v^3+2v^4)
G = pmul(pmul([1, -2], [1, -4, 2]), [1, -8, 20, -16, 2])
assert G[0] == 1 and all(x % 2 == 0 for x in G[1:])
rho = [0] + [x // 2 for x in G[1:]]
# Laurent check: u^15 * G(u^-2) = sum_{j odd, |j|<=15} y^j.  Represent Laurent polys as dict.
def lmul(a, b):
    r = {}
    for i, x in a.items():
        for j, y in b.items():
            r[i + j] = r.get(i + j, 0) + x * y
    return {k: v for k, v in r.items() if v}


u = {1: 1, -1: 1}
upow = [{0: 1}]
for _ in range(16):
    upow.append(lmul(upow[-1], u))
lhs = {}
for d, g in enumerate(G):
    for e, x in upow[15 - 2 * d].items():
        lhs[e] = lhs.get(e, 0) + g * x
lhs = {k: v for k, v in lhs.items() if v}
assert lhs == {j: 1 for j in range(-15, 16, 2)}, lhs
print("step 2 identity u^15 (1+2rho(u^-2)) = y^-15 P(y^2): OK; deg rho =", len(rho) - 1)

rpow = [[1]]
for _ in range(60):
    rpow.append(pmul(rpow[-1], rho))


def expansion(n):
    N = 15 * n // 2
    tot = 0
    for i in range(n + 1):
        for d, r in enumerate(rpow[i]):
            if r:
                tot += comb(n, i) * 2**i * r * comb(2 * N - 2 * d, N - d)
    return tot


c = [1]
vals = {0: 1}
for n in range(1, 41):
    c = step(c)
    vals[n] = c[15 * n // 2]
for n in range(2, 41, 2):
    assert expansion(n) == vals[n], n
print("step 3 expansion equals a(n) for even n in 2..40: OK")


# --- 4: step 5 ---------------------------------------------------------------
def E(i, d, m):
    n = 2 * m
    N = 15 * m
    f = Fraction(comb(n, i)) * Fraction(2) ** (i - d) * rpow[i][d]
    for t in range(d):
        f *= N - t
    return f


worst = 99
for i in range(1, 6):
    for d in range(i, 7 * i + 1):
        if rpow[i][d] == 0:
            continue
        deg = i + d
        vals_ = [E(i, d, m) for m in range(deg + 3)]
        diffs = []
        cur = vals_
        for k in range(deg + 3):
            diffs.append(cur[0])
            cur = [cur[j + 1] - cur[j] for j in range(len(cur) - 1)]
        assert diffs[deg + 1] == 0 and diffs[deg + 2] == 0, (i, d)
        mv = min(v2(x) for x in diffs[: deg + 1])
        worst = min(worst, mv)
        assert mv >= 1, (i, d, mv)
        # also direct values far out
        for m in (10**6 + 1, 2**40 + 3, 3 * 2**33 + 1, 12345677):
            assert v2(E(i, d, m)) >= 1
print("step 5, i <= 5: all Newton differences have v2 >=", worst)
for i in range(6, 2001):
    assert 7 * i < 2**i - 1
    assert max(s2(d) for d in range(i, 7 * i + 1)) <= i - 1
print("step 5, 6 <= i <= 2000: s2(d) <= i-1 for i <= d <= 7i: OK")
# sharpness remark: E(1,1;n) = -7 n N
for m in range(1, 50):
    assert E(1, 1, m) == -7 * (2 * m) * (15 * m)
print("E(1,1;n) = -7 n N: OK")
