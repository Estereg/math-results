#!/usr/bin/env python3
"""Statistics of the Dirac (or --ore) certificates: patterns, depths, split types, leaf chains, symmetry orbits."""
import sys, collections
from common import all_classes, tree_nodes, depth, pattern, blocks, canon_world, closure

ore = '--ore' in sys.argv
roots = []          # (ci, shape, root node)
for ci, cls, store in all_classes(ore):
    for st, t in store.items():
        roots.append((ci, cls, st, t))
print('roots:', len(roots))

# --- root patterns
pat_count = collections.Counter(); pat_depth = collections.defaultdict(collections.Counter)
dist = collections.Counter(); asym_pat = collections.Counter()
orbits = collections.defaultdict(list); exact = collections.defaultdict(list)
for ci, cls, st, t in roots:
    w = t[1]
    p = pattern(w); d = len(p) - 1
    dist[d] += 1
    pat_count[p] += 1; pat_depth[p][depth(t)] += 1
    asym_pat[pattern(w, symmetric=False)] += 1
    orbits[canon_world(w)].append((ci, st))
    exact[(tuple(w[0]), tuple(w[1]), frozenset(w[2]), frozenset(w[3]))].append((ci, st))
print('edge distance |E(X)\\E(X\')| of root worlds:', dict(sorted(dist.items())))
print('distinct root worlds (exact):', len(exact))
print('orbits of root worlds under reversal of X, of X\', and X<->X\' :', len(orbits))
print('distinct block patterns (signed permutations of common blocks), up to symmetry:', len(pat_count),
      ' without X<->X\' symmetry:', len(asym_pat))
by_d = collections.Counter(len(p) - 1 for p in pat_count)
print('  patterns by distance:', dict(sorted(by_d.items())))

def fmt(p):
    return ' '.join(('%d%s' % (b + 1, {1: '', -1: "'", 0: '.'}[s])) for b, s in p)
print('\npattern (X\' as signed sequence of the blocks 1..t of X; \' = reversed) : #roots, depth histogram')
for p, c in sorted(pat_count.items(), key=lambda x: (len(x[0]), -x[1])):
    print('  %-22s %5d  %s' % (fmt(p), c, dict(sorted(pat_depth[p].items()))))

# --- node statistics
seen = set(); splits = collections.Counter(); ytype = collections.Counter(); nchild = collections.Counter()
leafmoves = collections.Counter(); leafrot = collections.Counter(); leafd = collections.Counter()
node_d = collections.Counter(); nodes = 0
for ci, cls, st, t in roots:
    for x in tree_nodes(t):
        if id(x) in seen: continue
        seen.add(id(x)); nodes += 1
        w = x[1]; kinds = w[0]; k = len(kinds)
        if x[0] == 'goal':
            ch = x[2], x[3]
            nm = len(x[2]) + len(x[3]) - 2
            leafmoves[nm] += 1
            leafd[len(pattern(w)) - 1] += 1
            continue
        _, _, Y, c, c2, children = x
        f, l = Y[0][0], Y[-1][0]
        cc = f if c == 'A' else c; cc2 = l if c2 == 'B' else c2
        if c in ('A', f) and c2 in ('B', l): kind = 'ends of Y (classical crossing)'
        elif cc == cc2: kind = "c = c'"
        elif cc in (f,) or cc2 in (l,) or c == 'A' or c2 == 'B': kind = 'one end of Y + other point'
        else: kind = 'two inner points'
        splits[kind] += 1
        X = tuple((i, 1) for i in range(k))
        def same(a, b):
            a = tuple((i, d if kinds[i] == 's' else 1) for i, d in a)
            b = tuple((i, d if kinds[i] == 's' else 1) for i, d in b)
            rb = tuple((i, (-d if kinds[i] == 's' else 1)) for (i, d) in reversed(b))
            return a == b or a == rb
        if same(Y, X): yt = 'Y = X'
        elif same(Y, w[1]): yt = "Y = X'"
        else: yt = 'Y other'
        ytype[yt] += 1
        nchild[len(children)] += 1
        node_d[len(pattern(w)) - 1] += 1
print('\ndistinct nodes:', nodes)
print('split pair types:', dict(splits))
print('split ordering Y:', dict(ytype))
print('children per split:', dict(sorted(nchild.items())))
print('edge distance of split worlds:', dict(sorted(node_d.items())))
print('edge distance of leaf worlds:', dict(sorted(leafd.items())))
print('moves per leaf (both chains):', dict(sorted(leafmoves.items())))
