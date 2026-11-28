"""A401159 hostile check. argv[1] = OEIS b-file b401159.txt.

T(n,m) = number of binary n x m matrices with at most two 1's in each row and in each column.
1. Brute force over all 2^(nm) matrices for nm <= 20, compared with the b-file triangle (offset 1,1,
   rows n = 1, 2, ..., entries m = 1..n).
2. Column-by-column count for m = 2, 3 and n <= 12 (columns as bitmasks, row-count vector tracked).
3. Exact comparison with the two conjectured formulas and with the proof's intermediate expression
   (1 + n + C(n,2))^3 - n^4 + C(n,2).
"""
import sys
from fractions import Fraction
from itertools import product
from math import comb

b = [int(l.split()[1]) for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
tri = {}
i = 0
n = 1
while i < len(b):
    for m in range(1, n + 1):
        if i < len(b):
            tri[(n, m)] = b[i]; i += 1
    n += 1
print("b-file triangle entries:", len(tri), "rows up to", max(n for n, _ in tri))


def brute(n, m):
    c = 0
    for bits in range(1 << (n * m)):
        rows = [(bits >> (r * m)) & ((1 << m) - 1) for r in range(n)]
        if any(bin(r).count("1") > 2 for r in rows):
            continue
        if all(sum((r >> j) & 1 for r in rows) <= 2 for j in range(m)):
            c += 1
    return c


for (n, m), v in sorted(tri.items()):
    if n * m <= 20:
        assert brute(n, m) == v, (n, m)
print("brute force = b-file for all entries with nm <= 20")


def by_columns(n, m):
    cols = [c for c in range(1 << n) if bin(c).count("1") <= 2]
    states = {(0,) * n: 1}
    for _ in range(m):
        new = {}
        for st, w in states.items():
            for c in cols:
                ns = tuple(st[r] + ((c >> r) & 1) for r in range(n))
                if max(ns) <= 2:
                    new[ns] = new.get(ns, 0) + w
        states = new
    return sum(states.values())


def A086601(n):
    return (n * (n + 1) // 2 + 1) ** 2


def conj3(n):
    return 1 + n + Fraction(11, 4) * n**2 + Fraction(13, 8) * n**3 + Fraction(1, 8) * n**4 + Fraction(3, 8) * n**5 + Fraction(1, 8) * n**6


def proof3(n):
    c2 = n * (n - 1) // 2  # C(n,2) as a polynomial, valid for negative n too
    A = 1 + n + c2
    return A**3 - n**4 + c2


for n in range(1, 13):
    t2, t3 = by_columns(n, 2), by_columns(n, 3)
    assert t2 == A086601(n), n
    assert t3 == conj3(n) == proof3(n), (n, t3, conj3(n), proof3(n))
    for m in (2, 3):
        key = (max(n, m), min(n, m))
        if key in tri:
            assert tri[key] == (t2 if m == 2 else t3), key
print("T(n,2) = A086601(n) and T(n,3) = conjectured polynomial = proof's expression, n = 1..12")
# polynomial identity: both sides have degree 6, so 7 points suffice; check 50
assert all(conj3(n) == proof3(n) for n in range(-25, 25))
print("polynomial identity checked at 50 integer points (degree 6)")
