"""Referee: A401159 independent brute force (column-profile DP over rows as bitmasks, different from authors')."""
from fractions import Fraction as F
from itertools import product
def T(n, m):
    # enumerate all n x m 0/1 matrices as n rows of m bits, straight from the definition (plain enumeration)
    cnt = 0
    rows = [r for r in range(1 << m) if bin(r).count('1') <= 2]
    def rec(i, cols):
        nonlocal cnt
        if i == n:
            cnt += 1; return
        for r in rows:
            c2 = list(cols); ok = True
            for j in range(m):
                if (r >> j) & 1:
                    c2[j] += 1
                    if c2[j] > 2: ok = False; break
            if ok: rec(i + 1, c2)
    rec(0, [0] * m)
    return cnt
def full(n, m):   # totally naive: all 2^(nm) matrices
    c = 0
    for M in product((0, 1), repeat=n * m):
        if all(sum(M[i * m:(i + 1) * m]) <= 2 for i in range(n)) and all(sum(M[j::m]) <= 2 for j in range(m)): c += 1
    return c
data = [2,4,16,7,49,265,11,121,1081,7343,16,256,3481,37441,304186,22,484,9367,149311,1859926,17525812,29,841,22009,490631,8871241,124920349,1336221251,37,1369,46585,1386781,34589641,694936117,10876066069,129980132305,46,2116,90811,3481543,114849676,3146625406,69238840861,1189279402021,15686404067098,56,3136,165661]
tri = {}; i = 0
for n in range(1, 11):
    for m in range(1, n + 1):
        if i < len(data): tri[(n, m)] = data[i]; i += 1
A086601 = lambda n: (n * (n + 1) // 2 + 1) ** 2          # (A000217(n)+1)^2, offset 0
c3 = lambda n: 1 + n + F(11, 4) * n**2 + F(13, 8) * n**3 + F(1, 8) * n**4 + F(3, 8) * n**5 + F(1, 8) * n**6
for n, m in [(1,1),(2,2),(3,2),(3,3),(4,2),(4,3),(2,3),(5,2)]:
    assert full(n, m) == T(n, m)
for n in range(1, 11):
    t2 = T(n, 2); t3 = T(n, 3) if n <= 8 else None
    o2 = tri.get((n, 2), tri.get((2, n))); o3 = tri.get((n, 3), tri.get((3, n)))
    print(n, 'T(n,2)', t2, A086601(n), o2, '| T(n,3)', t3, c3(n), o3)
    assert t2 == A086601(n) and (o2 is None or o2 == t2)
    assert t3 is None or t3 == c3(n)
    assert o3 is None or o3 == c3(n)
# symbolic identity: expand (1+n+n(n-1)/2)^3 - n^4 + n(n-1)/2 by hand-coded polynomial arithmetic
def pm(a, b):
    r = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b): r[i + j] += x * y
    return r
A = [F(1), F(1, 2), F(1, 2)]
P = pm(pm(A, A), A)
P[4] -= 1; P[1] -= F(1, 2); P[2] += F(1, 2)
print('expanded:', P); assert P == [1, 1, F(11, 4), F(13, 8), F(1, 8), F(3, 8), F(1, 8)]
