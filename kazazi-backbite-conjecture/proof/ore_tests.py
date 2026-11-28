#!/usr/bin/env python3
"""End-to-end tests for the Ore-type variant (certs_ore/): graphs with d(x)+d(y) >= n for all non-adjacent x != y.
  ore_tests.py random NINST SEED NMIN NMAX     random Ore graphs (often with vertices of degree < n/2)
  ore_tests.py small < graphs.g6               all graphs of the input that satisfy Ore's condition, exhaustively"""
import sys, random
from itertools import combinations
import cert, coverage_test
from gen_lemmas import classes, build as gbuild
from cert import match_models, replay, is_path
from coverage_test import exits_given, exits_canonical, canon, cert_for
cert.ORE = True; coverage_test.CERTDIR = 'certs_ore'

def is_ore(adj, n):
    return all(y in adj[x] or len(adj[x]) + len(adj[y]) >= n for x in range(n) for y in range(x + 1, n))

cl = classes(); clidx = {c: i for i, c in enumerate(cl)}; usedports = {}
def check_P(adj, n, P, m, tot):
    """all moves at P[0] and all pairs of exits"""
    ex = exits_given(adj, P, m)
    assert ex, 'no exit'
    a = P[0]
    for j in range(1, n):
        if j == m or P[j] not in adj[a]: continue
        P2 = P[:j][::-1] + P[j:]; e2 = m if j < m else j - m
        ex2 = exits_given(adj, P2, e2); assert ex2
        for c1, E1 in ex.items():
            for c2, E2 in ex2.items():
                marks = {m, j}
                if 0 < c1 < n: marks.add(c1)
                if 0 < c2 < j: marks.add(j - c2)
                elif j < c2 < n: marks.add(c2)
                bs = sorted(marks); k = len(bs) + 1
                pos = {b: i + 1 for i, b in enumerate(bs)}; pos[0] = 0; pos[n] = k
                cw = pos[j]; c2i = 0 if c2 == 0 else (cw - pos[j - c2] if c2 < j else (cw if c2 == j else pos[c2]))
                cls = (k, pos[m], cw, pos[c1], c2i)
                if cls not in usedports: usedports[cls] = gbuild(*cls, None, dry=True)
                used = usedports[cls]; bounds = [0] + bs + [n]; st = []
                for t in range(k):
                    ln = bounds[t + 1] - bounds[t]; f = (t, 'F') in used; l = (t, 'L') in used
                    st.append(('X' if ln == 1 else 'FL' if ln == 2 else 'FSL') if f and l else ('F' if ln == 1 else 'FS') if f else ('L' if ln == 1 else 'SL') if l else 'S')
                st = tuple(st); store = cert_for(clidx[cls]); tr = store.get(st)
                if tr is None:
                    w = gbuild(*cls, st); tr = next(t_ for t_ in store.values() if t_[1] == w)
                ms = match_models(tr[1], adj, E1, E2); assert ms
                s = {'go': 0, 'goal': 0}; replay(tr, ms[0], E1, E2, s)
                tot['pairs'] += 1; tot['go'] += s['go']; tot['goal'] += s['goal']

if sys.argv[1] == 'random':
    ninst, seed, nmin, nmax = map(int, sys.argv[2:6]); rng = random.Random(seed)
    tot = {'instances': 0, 'non-Dirac': 0, 'pairs': 0, 'go': 0, 'goal': 0}
    while tot['instances'] < ninst:
        n = rng.randint(nmin, nmax); P = list(range(n)); rng.shuffle(P)
        m = rng.randint(1, n - 1); u, v = P[m - 1], P[m]
        adj = [set() for _ in range(n)]
        def add(a, b): adj[a].add(b); adj[b].add(a)
        for i in range(n - 1):
            if i != m - 1: add(P[i], P[i + 1])
        p = rng.choice([0, 0, 0.1, 0.25])
        for a, b in combinations(range(n), 2):
            if {a, b} != {u, v} and rng.random() < p: add(a, b)
        # make it an Ore graph with few extra edges: repeatedly repair a violating pair
        ok = True
        for _ in range(10 * n * n):
            bad = [(x, y) for x in range(n) for y in range(x + 1, n) if y not in adj[x] and len(adj[x]) + len(adj[y]) < n]
            if not bad: break
            x, y = rng.choice(bad)
            if {x, y} != {u, v} and rng.random() < 0.7: add(x, y)
            else:
                z = rng.choice([x, y]); cand = [t for t in range(n) if t != z and t not in adj[z] and {t, z} != {u, v}]
                if not cand: ok = False; break
                add(z, rng.choice(cand))
        if not ok or not is_ore(adj, n) or v in adj[u]: continue
        tot['instances'] += 1; tot['non-Dirac'] += any(2 * len(a) < n for a in adj)
        check_P(adj, n, P, m, tot)
    print(tot)
else:
    from exhaustive_small import read_g6, ham_paths_through
    tot = {'graphs': 0, 'non-Dirac': 0, 'uv': 0, 'paths': 0, 'pairs': 0, 'go': 0, 'goal': 0}
    for line in sys.stdin:
        n, adj = read_g6(line)
        if not is_ore(adj, n) or all(len(a) == n - 1 for a in adj): continue
        tot['graphs'] += 1; tot['non-Dirac'] += any(2 * len(a) < n for a in adj)
        for u in range(n):
            for v in range(n):
                if u == v or v in adj[u]: continue
                tot['uv'] += 1
                for P in ham_paths_through(adj, n, u, v):
                    tot['paths'] += 1; check_P(adj, n, P, P.index(u) + 1, tot)
    print(tot)
