#!/usr/bin/env python3
"""Second, independent check of Theorem B and of the literal WOWII 343 / 342 / 344 (annihilation number of the
COMPLEMENT), using the referee's leaf-augmentation generator and 4-state DP (../referee/trees_ref.py) instead of
the level-sequence generator and greedy of verify342.py. Everything here is computed from adjacency lists and the
literal definitions (complement degrees are computed from the complement adjacency).  usage: verify343_ref.py NMAX"""
import sys
sys.path.insert(0, '../referee')
from trees_ref import gen, from_canon, gamma_t, annihilation, ncomp, A000055
NMAX = int(sys.argv[1])
for n, level in gen(NMAX):
    assert len(level) == A000055[n]
    if n < 3: continue
    eq343 = 0; withD2 = 0
    for s in level:
        adj = from_canon(s); g = gamma_t(adj)
        V = range(n)
        cadj = [[w for w in V if w != v and w not in adj[v]] for v in V]       # complement of T
        Ac = annihilation(cadj); A = annihilation(adj)
        deg = [len(a) for a in adj]
        D2 = [v for v in V if deg[v] == 2]
        c2 = ncomp(adj, D2)
        L = [v for v in V if deg[v] == 1]
        S = {v for v in V if any(deg[w] == 1 for w in adj[v])}
        iso = sum(1 for v in S if not any(w in S for w in adj[v]))
        is_path = max(deg) <= 2
        if is_path and n % 4 == 2: assert 2 * g == n + c2 + 1, s
        else: assert 2 * g <= n + c2, ('Theorem B fails', s)
        assert n // 2 <= Ac, s
        if D2:
            withD2 += 1
            assert g <= Ac + (c2 + 1) // 2, ('343 literal fails', s)
            assert g <= A + (c2 + 1) // 2, ('343 with A(T) fails', s)
            if g == Ac + (c2 + 1) // 2: eq343 += 1
        assert 2 * g <= n + iso, ('332 fails', s)
        assert g <= Ac + (iso + 1) // 2, ('342 literal fails', s)
        assert g <= Ac - 1 + ncomp(adj, set(S) | set(L)), ('344 literal fails', s)
    print(f'n={n}: {len(level)} trees OK; with a degree-2 vertex: {withD2}; equality in literal 343: {eq343}', flush=True)
