#!/usr/bin/env python3
"""Negative control for the test harness: on graphs that do NOT satisfy min degree >= n/2 and for which the edge-deletion
statement (Proposition 4) is false, the replay of the certificates must fail somewhere (it does: Lemma 1 fails in the
concrete graph, or two exits are in different components).  usage: negative_control.py GRAPH6 [GRAPH6 ...]"""
import sys, collections
from gen_lemmas import classes, build as gbuild
from cert import match_models, replay, ReplayError
from coverage_test import exits_given, cert_for
from exhaustive_small import read_g6, ham_paths_through

def components(adj, n):
    """components of R(F) by brute force: map path -> component id"""
    paths = set()
    def dfs(p, used):
        if len(p) == n:
            paths.add(tuple(p) if p[0] < p[-1] else tuple(p[::-1])); return
        for y in adj[p[-1]]:
            if not used >> y & 1: p.append(y); dfs(p, used | 1 << y); p.pop()
    for s in range(n): dfs([s], 1 << s)
    comp = {}; cid = 0
    for p in paths:
        if p in comp: continue
        comp[p] = cid; st = [p]
        while st:
            q = list(st.pop())
            for qq in (q, q[::-1]):
                for k in range(2, n):
                    if qq[k] in adj[qq[0]]:
                        r = qq[k - 1::-1] + qq[k:]; r = tuple(r) if r[0] < r[-1] else tuple(r[::-1])
                        if r not in comp: comp[r] = cid; st.append(r)
        cid += 1
    return comp, cid

cl = classes(); clidx = {c: i for i, c in enumerate(cl)}
for g6 in sys.argv[1:]:
    n, adj = read_g6(g6)
    comp, ncomp = components(adj, n)
    print('%s: n=%d, min degree %d, Hamiltonian paths %d, components of R: %d' % (g6, n, min(len(a) for a in adj), len(comp), ncomp))
    out = collections.Counter(); diffcomp = 0
    for u in range(n):
        for v in range(n):
            if u == v or v in adj[u]: continue
            for P in ham_paths_through(adj, n, u, v):
                m = P.index(u) + 1; ex = exits_given(adj, P, m)
                if not ex: out['P without exit'] += 1; continue
                a = P[0]
                for j in range(1, n):
                    if j == m or P[j] not in adj[a]: continue
                    P2 = P[:j][::-1] + P[j:]; e2 = m if j < m else j - m
                    for c1, E1 in ex.items():
                        for c2, E2 in exits_given(adj, P2, e2).items():
                            k1 = tuple(E1) if E1[0] < E1[-1] else tuple(E1[::-1]); k2 = tuple(E2) if E2[0] < E2[-1] else tuple(E2[::-1])
                            same = comp[k1] == comp[k2]
                            if not same: diffcomp += 1
                            marks = {m, j}
                            if 0 < c1 < n: marks.add(c1)
                            if 0 < c2 < j: marks.add(j - c2)
                            elif j < c2 < n: marks.add(c2)
                            bs = sorted(marks); k = len(bs) + 1
                            pos = {b: i + 1 for i, b in enumerate(bs)}; pos[0] = 0; pos[n] = k
                            cw = pos[j]; c2i = 0 if c2 == 0 else (cw - pos[j - c2] if c2 < j else (cw if c2 == j else pos[c2]))
                            cls = (k, pos[m], cw, pos[c1], c2i)
                            used = gbuild(*cls, None, dry=True); bounds = [0] + bs + [n]; st = []
                            for t in range(k):
                                ln = bounds[t + 1] - bounds[t]; f = (t, 'F') in used; l = (t, 'L') in used
                                st.append(('X' if ln == 1 else 'FL' if ln == 2 else 'FSL') if f and l else ('F' if ln == 1 else 'FS') if f else ('L' if ln == 1 else 'SL') if l else 'S')
                            store = cert_for(clidx[cls]); tr = store.get(tuple(st))
                            if tr is None:
                                w = gbuild(*cls, tuple(st)); tr = next(t_ for t_ in store.values() if t_[1] == w)
                            ms = match_models(tr[1], adj, E1, E2)
                            assert ms
                            try:
                                replay(tr, ms[0], E1, E2, {'go': 0, 'goal': 0})
                                out['replay ok (exits in same component: %s)' % same] += 1
                            except ReplayError as e_:
                                out['replay FAILS: ' + str(e_).split(':')[0][:45] + ' (same component: %s)' % same] += 1
    for k_, v_ in sorted(out.items()): print('   %7d  %s' % (v_, k_))
    print('   pairs of exits in different components of R(F):', diffcomp)
