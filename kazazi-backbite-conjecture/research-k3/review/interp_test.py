#!/usr/bin/env python3
"""Task 5: vertex-level test of the 'interpolation' idea of REPORT §8.2: for Hamiltonian paths X, X' of a Dirac graph
with d(X,X') = k >= 2, is there a Hamiltonian path Y with d(X,Y) < k and d(Y,X') < k?"""
import sys, random, collections, itertools
sys.path.insert(0, '.')
from replay_check import random_graph, is_dirac, is_ore, edges, dist

def all_hp(n, adj):
    out = []
    def rec(path, seen):
        if len(path) == n:
            if path[0] < path[-1]: out.append(tuple(path))
            return
        for y in adj[path[-1]]:
            if y not in seen:
                seen.add(y); path.append(y); rec(path, seen); path.pop(); seen.discard(y)
    for s in range(n): rec([s], {s})
    return out

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7)
cond = is_ore if '--ore' in sys.argv else is_dirac
st = collections.Counter(); examples = []
for gi in range(int(sys.argv[2]) if len(sys.argv) > 2 else 60):
    n = rng.choice([7, 8, 9])
    adj = random_graph(n, rng, cond)
    H = all_hp(n, adj)
    if len(H) > 60000: continue
    st['graphs'] += 1
    E = [edges(p) for p in H]
    for _ in range(300):
        a, b = rng.randrange(len(H)), rng.randrange(len(H))
        k = len(E[a] - E[b])
        if k < 2: continue
        ok = any(len(E[a] - E[y]) < k and len(E[y] - E[b]) < k for y in range(len(H)))
        st['k=%d %s' % (k, 'interpolates' if ok else 'NO Y')] += 1
        if not ok and (k >= 3 or len(examples) < 3): examples.append((n, None, H[a], H[b], k, [sorted(adj[x]) for x in range(n)]))
for k, v in sorted(st.items()): print(k, v)
for ex in sorted(examples, key=lambda e: -e[4])[:4]: print('example: n=%d X=%s Xp=%s k=%d adj=%s' % (ex[0], ex[2], ex[3], ex[4], ex[5]))
