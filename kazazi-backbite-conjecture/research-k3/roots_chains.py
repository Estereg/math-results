#!/usr/bin/env python3
"""For each of the 3304 root worlds: a shortest chain X -> X' in R_3(W) (valid arrangements, junction distance <= 3),
preferring chains with few distance-3 steps. Writes out_roots.pkl = {(class, shape): (world, chain)}."""
import pickle, collections, sys
from common import all_classes
from arr import valid_arrangements, canon_arr

def best_chain(w, kmax=3):
    kinds, Xp = w[0], w[1]; n = len(kinds)
    V = valid_arrangements(w)
    X = canon_arr(kinds, [(i, 1) for i in range(n)]); Xc = canon_arr(kinds, list(Xp))
    keys = list(V)
    # lexicographic cost: (number of 3-steps, number of 2-steps, number of steps) via Dijkstra on small graphs
    import heapq
    def cost(d): return (1 if d == 3 else 0, 1 if d == 2 else 0, 1)
    dist = {X: (0, 0, 0)}; par = {X: None}; pq = [((0, 0, 0), X)]
    while pq:
        c, z = heapq.heappop(pq)
        if dist.get(z) != c: continue
        if z == Xc: break
        for y in keys:
            d = len(V[z] - V[y])
            if 1 <= d <= kmax:
                cd = cost(d); nc = (c[0] + cd[0], c[1] + cd[1], c[2] + cd[2])
                if y not in dist or nc < dist[y]:
                    dist[y] = nc; par[y] = z; heapq.heappush(pq, (nc, y))
    if Xc not in dist: return None, None
    ch = [Xc]
    while par[ch[-1]] is not None: ch.append(par[ch[-1]])
    return ch[::-1], dist[Xc]

out = {}; prof = collections.Counter(); lens = collections.Counter()
for ci, cls, store in all_classes():
    for st, t in store.items():
        ch, c = best_chain(t[1])
        assert ch is not None, (ci, st)
        out[(ci, st)] = (t[1], ch)
        prof[(c[0], c[1])] += 1; lens[c[2]] += 1
pickle.dump(out, open('out_roots.pkl', 'wb'))
print('roots:', len(out))
print('(number of L3-steps, number of L2-steps) in the chain:', dict(sorted(prof.items())))
print('chain length (steps):', dict(sorted(lens.items())))
