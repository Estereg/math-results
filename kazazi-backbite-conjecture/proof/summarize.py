#!/usr/bin/env python3
"""Summary of the stored certificates (certs/class_XX.pkl.gz)."""
import pickle, gzip, glob, collections
from gen_lemmas import classes
from cert import tree_stats
cl = classes()
nv = 0; dh = collections.Counter(); nodes = 0; go = 0; goal = 0; maxn = 0; segs = collections.Counter(); pairs = collections.Counter(); maxitems = 0; chainlen = collections.Counter()
missing = []
for ci, cls in enumerate(cl):
    try: c, store = pickle.load(gzip.open('certs/class_%02d.pkl.gz' % ci, 'rb'))
    except FileNotFoundError: missing.append(ci); continue
    assert c == cls
    for st, t in store.items():
        nv += 1; n, d = tree_stats(t); dh[d] += 1; nodes += n; maxn = max(maxn, n)
        seen = set(); stack = [t]
        while stack:
            x = stack.pop()
            if id(x) in seen: continue
            seen.add(id(x)); maxitems = max(maxitems, len(x[1][0]))
            if x[0] == 'goal':
                goal += 1; chainlen[len(x[2]) + len(x[3]) - 2] += 1
            else:
                go += 1; segs[sum(1 for k in x[1][0] if k == 's')] += 1
                c1, c2 = x[3], x[4]
                Y = x[2]; first = Y[0][0]; last = Y[-1][0]
                kind = 'ends (classical Ore)' if (c1 in ('A', first) and c2 in ('B', last)) else ('c = c\'' if c1 == c2 else 'other pair')
                pairs[kind] += 1
                for _, ch in x[5]: stack.append(ch)
print('classes with certificates: %d / %d   missing: %s' % (len(cl) - len(missing), len(cl), missing))
print('variants (worlds) proved:', nv)
print('depth of proof tree (number of nested (GO) splits):', dict(sorted(dh.items())))
print('tree nodes in total: %d  ((GO) nodes: %d, goal leaves: %d), largest tree: %d nodes, largest world: %d items' % (nodes, go, goal, maxn, maxitems))
print('(GO) nodes by number of segments in the world:', dict(sorted(segs.items())))
print('(GO) applications by type of pair:', dict(pairs))
print('goal leaves by total number of symbolic moves:', dict(sorted(chainlen.items())))
