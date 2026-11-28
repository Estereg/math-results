"""A400778 table checks, independent of the authors' code.

argv[1] = OEIS b-file b400778.txt, argv[2] = output of mirror_review (lines "n k T_ray T_gf2").
1. Decode the antidiagonal order (offset 1, T(1,1), T(1,2), T(2,1), ... ; symmetric, so the
   direction inside an antidiagonal does not matter) and compare with the brute force.
2. Check the five conjectured row formulas on every b-file entry they apply to (evidence only).
3. Check the prior-art product formula (Shtabtsovsky, Zenodo 10.5281/zenodo.24546586)
     T(n,k) = 4^((n-1)(k-1)) prod_{1<=l<n/2} prod_{1<=m<k/2} (1 - cos^2(pi l/n) cos^2(pi m/k))
   on every b-file entry, in 250-digit decimal arithmetic.
"""
import sys
from decimal import Decimal, getcontext

getcontext().prec = 250

vals = [int(l.split()[1]) for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
T = {}
idx = 0
s = 2
while idx < len(vals):
    for n in range(1, s):
        k = s - n
        if idx < len(vals):
            T[(n, k)] = vals[idx]
            idx += 1
    s += 1
assert all(T[(n, k)] == T[(k, n)] for (n, k) in T if (k, n) in T)
print("b-file entries:", len(T), " symmetric: OK")

bad = 0
for line in open(sys.argv[2]):
    n, k, a, b = map(int, line.split())
    ok = a == b == T[(n, k)]
    bad += not ok
    print(f"  brute ({n},{k}): ray={a} gf2={b} oeis={T[(n, k)]} {'OK' if ok else 'MISMATCH'}")
print("brute-force mismatches:", bad)


def A001353(k):
    a, b = 0, 1
    for _ in range(k):
        a, b = b, 4 * b - a
    return a


rec = {4: ([64, -512], 4), 5: ([256, -11776, 65536, -65536], 6), 6: ([1024, -237568, 12582912, -150994944], 6)}
checked = 0
for (n, k), v in T.items():
    if n == 2:
        assert v == 4 ** (k - 1); checked += 1
    if n == 3:
        assert v == 4 ** (k - 1) * A001353(k); checked += 1
    if n in rec:
        q, k0 = rec[n]
        if k >= k0:
            assert v == sum(c * T[(n, k - i - 1)] for i, c in enumerate(q)), (n, k); checked += 1
print("row conjectures hold on", checked, "applicable b-file entries")

# earlier starts claimed by the report: n=4 from k=3, n=5 and n=6 from k=5
for n, k in ((4, 3), (5, 5), (6, 5)):
    q, _ = rec[n]
    assert T[(n, k)] == sum(c * T[(n, k - i - 1)] for i, c in enumerate(q)), (n, k)
print("earlier starting indices (4,3), (5,5), (6,5): OK")
for n, k in ((4, 2), (5, 4), (6, 4)):
    q, _ = rec[n]
    if k - len(q) >= 1:
        print(f"  ({n},{k}) residual:", T[(n, k)] - sum(c * T[(n, k - i - 1)] for i, c in enumerate(q)))


def pi_dec():
    # Machin
    def arctan_inv(x):
        x = Decimal(x); t = 1 / x; s = t; x2 = x * x; n = 1; sign = -1
        while True:
            t /= x2; term = t / (2 * n + 1)
            if term < Decimal(10) ** -(getcontext().prec + 5):
                return s
            s += sign * term; sign = -sign; n += 1
    return 16 * arctan_inv(5) - 4 * arctan_inv(239)


PI = pi_dec()


def cos(x):
    s = Decimal(1); t = Decimal(1); i = 0; x2 = x * x
    while True:
        i += 2; t = -t * x2 / (i * (i - 1))
        if abs(t) < Decimal(10) ** -(getcontext().prec + 5):
            return s
        s += t


bad = 0
for (n, k), v in T.items():
    p = Decimal(4) ** ((n - 1) * (k - 1))
    l = 1
    while 2 * l < n:
        m = 1
        while 2 * m < k:
            p *= 1 - cos(PI * l / n) ** 2 * cos(PI * m / k) ** 2
            m += 1
        l += 1
    r = int(p.to_integral_value())
    if r != v or abs(p - r) > Decimal(10) ** -100:
        bad += 1
print("product formula vs b-file: mismatches", bad, "of", len(T))
# inequality conjecture on the b-file
for (n, k), v in T.items():
    assert v <= 4 ** ((n - 1) * (k - 1))
    assert (v == 4 ** ((n - 1) * (k - 1))) == (n <= 2 or k <= 2)
print("bound conjecture and equality case hold on all b-file entries")
