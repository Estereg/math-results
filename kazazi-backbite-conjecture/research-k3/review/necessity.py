#!/usr/bin/env python3
"""Task 5 / §7 claims: exhaustive split-free closure in M_k (own DFS over valid arrangements).
 (a) the 8 (L2) and 43 (L3) pure roots that carry a split have no chain in R_1 resp. R_2;
 (b) least k such that each Key-Lemma root world (out_roots.pkl worlds) closes in R_k without splits."""
import sys, collections
sys.path.insert(0, '.')
import safeload, calc

def valid_arrangements(world):
    kinds, Xp, E, NE = world; n = len(kinds)
    X = tuple((i, 1) for i in range(n))
    known = {frozenset((('p', a), ('p', b))) for a, b in calc.closure(kinds, Xp, E)} | calc.junctions(kinds, X) | calc.junctions(kinds, Xp)
    def ends(i, d):
        if kinds[i] == 'v': return ('p', i), ('p', i)
        return (('F', i), ('L', i)) if d == 1 else (('L', i), ('F', i))
    out = {}
    path = []; used = set()
    def rec(last):
        if len(path) == n:
            a = tuple(path); r = calc.rev(kinds, a); f = calc.fix(kinds, a)
            key = min(f, r); out[key] = frozenset(calc.junctions(kinds, key)); return
        for i in range(n):
            if i in used: continue
            for d in ((1,) if kinds[i] == 'v' else (1, -1)):
                s, e = ends(i, d)
                if last is None or frozenset((last, s)) in known:
                    path.append((i, d)); used.add(i); rec(e); path.pop(); used.discard(i)
    rec(None)
    return out

def least_k(world):
    kinds = world[0]; n = len(kinds)
    V = valid_arrangements(world)
    X = tuple((i, 1) for i in range(n)); a = min(calc.fix(kinds, X), calc.rev(kinds, X))
    b = min(calc.fix(kinds, world[1]), calc.rev(kinds, world[1]))
    assert a in V and b in V
    for k in range(0, 6):
        seen = {a}; q = [a]
        for z in q:
            for y, J in V.items():
                if y not in seen and len(V[z] - J) <= k: seen.add(y); q.append(y)
        if b in seen: return k, len(V)
    return None, len(V)

for K in (2, 3):
    data = safeload.load('../out_pure_L%d.pkl' % K)
    h = collections.Counter()
    for r in data:
        t = r[3]
        k, nv = least_k(t[1])
        h[('split' if t[0] == 'go' else 'leaf', k)] += 1
    print('L%d pure roots: (node type, least k closing in R_k without split):' % K, dict(sorted(h.items(), key=str)))
roots = safeload.load('../out_roots.pkl')
h = collections.Counter()
for key, (w, ch) in roots.items(): h[least_k(w)[0]] += 1
print('Key-Lemma root worlds (out_roots.pkl): least k:', dict(sorted(h.items(), key=str)))
