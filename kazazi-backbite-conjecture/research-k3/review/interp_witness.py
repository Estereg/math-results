#!/usr/bin/env python3
"""Standalone check of a witness against the 'interpolation' idea of REPORT §8.2 at k = 3, in a Dirac graph."""
adj = [[1, 2, 3, 4], [0, 2, 4, 6], [0, 1, 4, 5], [0, 5, 6, 7], [0, 1, 2, 7], [2, 3, 6, 7], [1, 3, 5, 7], [3, 4, 5, 6]]
n = len(adj); A = [set(a) for a in adj]
assert all(y in A[x] for x in range(n) for y in A[x]) and all(x not in A[x] for x in range(n))
print('n =', n, 'degrees', sorted(len(a) for a in A), 'Dirac:', all(2 * len(a) >= n for a in A))
X = (1, 2, 0, 4, 7, 6, 5, 3); Xp = (1, 4, 0, 2, 5, 6, 7, 3)
E = lambda p: {frozenset(e) for e in zip(p, p[1:])}
hp = lambda p: sorted(p) == list(range(n)) and all(b in A[a] for a, b in zip(p, p[1:]))
assert hp(X) and hp(Xp)
paths = []
def rec(p):
    if len(p) == n:
        if p[0] < p[-1]: paths.append(tuple(p))
        return
    for y in A[p[-1]]:
        if y not in p: rec(p + [y])
for s in range(n): rec([s])
k = len(E(X) - E(Xp))
good = [Y for Y in paths if len(E(X) - E(Y)) < k and len(E(Y) - E(Xp)) < k]
print('Hamiltonian paths:', len(paths), '| d(X,Xp) =', k, '| interpolating Y:', len(good))
from collections import Counter
print('d(X,Y) for paths with d(Y,Xp) <= 2:', Counter(len(E(X) - E(Y)) for Y in paths if len(E(Y) - E(Xp)) <= 2))
