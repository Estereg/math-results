#!/usr/bin/env python3
"""Independent sanity sweep of Theorem thm:main on small graphs (no Lean, no repository code).
For every labelled graph on n <= 6 vertices: decide Ore's condition (distinct non-adjacent x, y:
d(x)+d(y) >= n), enumerate Hamiltonian paths, build R(G) on paths modulo reversal with the paper's
backbite (end w1, k >= 3, w1 ~ wk, result w_{k-1}..w1 wk..wn; at wn symmetrically), and test
connectivity. Also counts Ore graphs that are not Dirac, and disconnected R(G) among non-Ore graphs
(the harness can see disconnection). usage: python3 -I ore_sweep.py [NMAX]"""
import itertools, sys
NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6

def canon(p): return min(p, p[::-1])

def moves(p, adj):
    n = len(p)
    for q in (p, p[::-1]):
        for k in range(3, n + 1):              # 1-based target w_k
            if q[k - 1] in adj[q[0]]:
                yield q[:k - 1][::-1] + q[k - 1:]

def stats(n):
    pairs = list(itertools.combinations(range(n), 2))
    out = dict(graphs=0, ore=0, ore_not_dirac=0, ore_disconnected=0, nonore_disconnected=0, ore_empty=0)
    for mask in range(1 << len(pairs)):
        adj = [set() for _ in range(n)]
        for b, (x, y) in enumerate(pairs):
            if mask >> b & 1: adj[x].add(y); adj[y].add(x)
        out['graphs'] += 1
        deg = [len(a) for a in adj]
        ore = all(deg[x] + deg[y] >= n for x, y in pairs if y not in adj[x])
        dirac = all(2 * d >= n for d in deg)
        paths = {canon(p) for p in itertools.permutations(range(n))
                 if all(p[i + 1] in adj[p[i]] for i in range(n - 1))}
        # components of R(G)
        seen = set(); comps = 0
        for s in paths:
            if s in seen: continue
            comps += 1; stack = [s]; seen.add(s)
            while stack:
                p = stack.pop()
                for q in moves(p, adj):
                    c = canon(q)
                    assert c in paths
                    if c not in seen: seen.add(c); stack.append(c)
        if ore:
            out['ore'] += 1
            out['ore_not_dirac'] += not dirac
            out['ore_disconnected'] += comps > 1
            out['ore_empty'] += comps == 0
        else:
            out['nonore_disconnected'] += comps > 1
    return out

for n in range(0, NMAX + 1):
    print(n, stats(n), flush=True)
